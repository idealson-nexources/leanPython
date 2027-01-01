/- A whole call: `checksum(s)` for a text of digits, from `callFunc` to the number or to the `MemoryError`, as a function of what the memory answers to the two questions of the slice, **each in the world where it is put** (`docs/text-loop.md`).
After `KernelTextEnum.lean`; nothing of the program imports this file. -/
import LeanPython.VM.KernelTextRoom
import LeanPython.VM.KernelTextEnum
import LeanPython.VM.KernelDivide
set_option autoImplicit false

namespace LeanPython.VM.Kernel
open Resume M
open LeanPython.AST (BinOp CmpOp)
open LeanPython.VM (E)

-- ------------------------------------------------------------
-- The worlds of a call, named
-- ------------------------------------------------------------

/-- The world after a computation; where it never ends, the one before it. -/
def leads {α : Type} (x : End α) (w : World) : World := match x with | .ok _ t => t | .err t => t | .never => w
/-- The frame that the call `f(args)` opens in `w`. -/
noncomputable def frameOf (f : U) (args : Array Value) (w : World) : Frame :=
  (openFrame f args curFrame.ref curPos.ref (after (usualCall f args #[] tracing.ref Mon.watching.ref) w)).val
/-- The world where this frame is open and its depth not read yet. -/
noncomputable def openedAt (f : U) (args : Array Value) (w : World) : World :=
  after (openFrame f args curFrame.ref curPos.ref) (after (usualCall f args #[] tracing.ref Mon.watching.ref) w)
/-- **The world where the body of `f` begins**, for the call `f(args)` in `w`. -/
noncomputable def begun (f : U) (args : Array Value) (w : World) : World :=
  after tracing.get (entered (frameOf f args w) (depth.get (openedAt f args w)).val (after recLimit.get (after depth.get (openedAt f args w))))
/-- The world where a statement at this line begins. -/
def stands (line : Nat) (w : World) : World := after (setPos line) (after attending w)
/-- **The world where the second statement of a body, `v = o[…]`, asks for its item**: the first statement has run, `o` has its value, the position is that of the item. The parts of the slice are constants, which change nothing. -/
noncomputable def secondAsks (fr : Frame) (w : World) : World := match fr.code.body with
  | .mk ss lines _ =>
    let t := match ss[0]? with | some s => leads (view (execB fr s) (stands lines[0]! w)) (stands lines[0]! w) | none => w
    match ss[1]? with
    | some (S.assign _ (E.sub p o _)) => after (setPos p) (leads (view (quick evalB fr o) (stands lines[1]! t)) (stands lines[1]! t))
    | _ => t
/-- **The world where the slice of `f(x)`, called in `w`, puts its first question to the memory.** The second one is put in `asked (n - 1)` of it. -/
noncomputable def sliceAsks (f : U) (args : Array Value) (w : World) : World := secondAsks (frameOf f args w) (begun f args w)

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} {s t : Stock} {F : Frame → Option Vars} {d : Nat}
/-- **`told_goes`, from one world**: what the body does is asked of the one world where it begins, which is named; so the outcome may be a function of this world. -/
theorem told_goes_at (R : Runtime X T Easy A) {f : U} {fd : FuncData} {args : Array Value} {o : Option Value} {ve : U} {given : Array Value} (fn : X.funcs f = some fd) (usual : Usual fd.code.info args.size)
    (fits : ∀ v ∈ args, X.quiet s.isList s.isDict v) (room : d < X.limit) (throws : o = none → 2 ≤ t.left ∧ X.mild ve) (w : World) (hw : Any.Told A s F d w)
    (body : F (frameOf f args w) = none → (frameOf f args w).code = fd.code → (frameOf f args w).globals = fd.globals → (frameOf f args w).builtins = fd.builtins →
      Any.Told A s (opened F (frameOf f args w) (Vars.of args)) (d + 1) (begun f args w) → ∃ σ : Vars, Goes (· = begun f args w) (bodyFrom (frameOf f args w) (frameOf f args w).code.body 0) o
      (Any.Told A t (opened F (frameOf f args w) σ) (d + 1)) fun e u => Thrown (fun s => Any.Told A s (opened F (frameOf f args w) σ) (d + 1)) t ve given e u) :
    Goes (· = w) (callFunc f args #[]) o (Any.Told A t F d) fun e u => Thrown (fun s => Any.Told A s F d) (t.less 1) ve given e u := by
  obtain ⟨fr, no, fc, fg, fb, enters⟩ := Any.held_enters R fn usual fits hw room
  have e0 := enters_iff.2 (enters s (Any.Told A s (opened F fr (Vars.of args)) (d + 1)) (fun u h => ⟨_, h⟩) (Any.held_calls R (Any.on_ F fr _)).toStill)
  obtain ⟨w1, w2, yes, op, deep, below, start⟩ := e0.opened
  have y := yes; have o' := op
  rw [says, view_lift] at y o'
  injection y with y1 y2; subst y2
  injection o' with o1 o2; subst o1; subst o2
  have dd : (depth.get (openedAt f args w)).val = d := deep
  have here : begun f args w = after tracing.get (entered (frameOf f args w) d (after recLimit.get (after depth.get (openedAt f args w)))) := by unfold begun; rw [dd]
  have told : Any.Told A s (opened F (frameOf f args w) (Vars.of args)) (d + 1) (begun f args w) := by rw [here]; exact e0.still.untraced_keeps _ start
  obtain ⟨σ, run⟩ := body no fc fg fb told
  have e := enters_iff.2 (enters t (Any.Told A t (opened F (frameOf f args w) σ) (d + 1)) (fun u h => ⟨_, h⟩) (Any.held_calls R (Any.on_ F _ σ)).toStill)
  cases o with
  | some v =>
    intro w' at_; subst at_
    obtain ⟨u, more, tu⟩ := run _ rfl
    rw [here] at more
    obtain ⟨u', all, deep', back⟩ := call_in_at f args #[] _ d v _ _ (Any.Past A t F (frameOf f args w')) e.still e.still' _ _ _ yes op deep below start u more tu ⟨_, _, tu⟩ e.ended (fun w => (R.written d w).1) e.look e.back e.calm
    exact ⟨u', all, Any.held_again R no deep' back⟩
  | none =>
    intro w' at_; subst at_
    obtain ⟨u, more, tu⟩ := run _ rfl
    rw [here] at more
    have q := quits_iff.2 (Any.held_quits R (F := F) (d0 := d) (fr := frameOf f args w') (σ := σ) (args := given) (throws rfl).1 (throws rfl).2 (raised u))
    obtain ⟨_, unwinds, still, alone, held⟩ := q.unwinds
    have kc := unwinds.caught _ tu
    obtain ⟨u', all, deep', ru⟩ := call_in_err f args #[] _ d _ _ _ _ e.still still _ _ _ yes op deep below u start more rfl kc (held _ kc) alone (fun w => (R.written d w).2) q.calm q.traced q.back q.kept.look
    refine ⟨_, all, ?_⟩
    have taken : Waits := R.taken
    rw [raised, taken]
    obtain ⟨a, x, is, na, nx, ⟨w0, old⟩, new⟩ := ru
    exact ⟨a, x, is, na, nx, Any.held_before R no old, Any.held_again R no deep' new⟩
end

-- ------------------------------------------------------------
-- The program, and what it computes
-- ------------------------------------------------------------

/-- `def checksum(s): a = b = 0; c = s[-2::-1]; for i, d in enumerate(c): if i % 2 == 0: b += int(d) else: a += int(d); total = b * 3 + a; return (10 - total % 10) % 10`, as it is compiled. `e`, `n`: the names `enumerate` and `int`. The `p`: positions. -/
def checkCode (e n : Nm) (p : Nat → Nat) (v : Nat → String) (l0 l1 l2 l3 l4 : Array Nat) (b0 b1 b2 b3 b4 : Bool) : Block :=
  .mk #[.assign #[.loc 1, .loc 2] (.const (.int 0)),
    .assign #[.loc 3] (.sub (p 0) (.loc 0 (v 0) (p 1)) (.slice (.const (.int (-2))) (.const .none) (.const (.int (-1))))),
    .for_ (p 2) (.seq (p 3) #[.loc 4, .loc 5] none) (.call (p 4) (.glob e (p 5)) #[.loc 3 (v 3) (p 6)])
      (.mk #[.ite (.cmp (p 7) (.bin (p 8) .mod (.loc 4 (v 4) (p 9)) (.const (.int 2))) #[(.eq, .const (.int 0))])
        (.mk #[.aug (.loc 2) .add (.call (p 10) (.glob n (p 11)) #[.loc 5 (v 5) (p 12)]) (p 13)] l1 b1)
        (.mk #[.aug (.loc 1) .add (.call (p 14) (.glob n (p 15)) #[.loc 5 (v 5) (p 16)]) (p 17)] l2 b2)] l3 b3)
      (.mk #[] l4 b4),
    .assign #[.loc 6] (.bin (p 18) .add (.bin (p 19) .mult (.loc 2 (v 2) (p 20)) (.const (.int 3))) (.loc 1 (v 1) (p 21))),
    .ret (.bin (p 22) .mod (.bin (p 23) .sub (.const (.int 10)) (.bin (p 24) .mod (.loc 6 (v 6) (p 25)) (.const (.int 10)))) (.const (.int 10)))] l0 b0

/-- The number that a digit writes. -/
def worth (c : Char) : Nat := c.toNat - 48
mutual
/-- The sum of the digits at the even places, 0, 2, 4…; of those at the odd ones. -/
def evens : List Char → Nat | [] => 0 | c :: l => worth c + odds l
def odds : List Char → Nat | [] => 0 | _ :: l => evens l
end
/-- **The check digit** of `l`, whose last character is that digit's place: the others are read from the right, those at the even places count three times; what is added to have a multiple of ten. -/
def checkOf (l : List Char) : Int := let r := l.dropLast.reverse; (10 - ((evens r * 3 + odds r : Nat) : Int) % 10) % 10

theorem sums_snoc (c : Char) : ∀ l : List Char, evens (l ++ [c]) = evens l + (if l.length % 2 = 0 then worth c else 0) ∧ odds (l ++ [c]) = odds l + (if l.length % 2 = 0 then 0 else worth c)
  | [] => by simp [evens, odds]
  | x :: l => by
    have ⟨a, b⟩ := sums_snoc c l
    simp only [List.cons_append, evens, odds, a, b, List.length_cons]
    constructor <;> split <;> split <;> omega
theorem sums_next {l : List Char} {k : Nat} (h : k < l.length) :
    evens (l.take (k + 1)) = evens (l.take k) + (if k % 2 = 0 then worth l[k] else 0) ∧ odds (l.take (k + 1)) = odds (l.take k) + (if k % 2 = 0 then 0 else worth l[k]) := by
  have := sums_snoc l[k] (l.take k)
  rwa [List.take_append_getElem, List.length_take, Nat.min_eq_left (Nat.le_of_lt h)] at this
/-- It lies between 0 and 9, and with it the weighted sum is a multiple of ten: no other number does both. -/
theorem check_spec (l : List Char) : 0 ≤ checkOf l ∧ checkOf l < 10 ∧ (10 : Int) ∣ ((evens l.dropLast.reverse * 3 + odds l.dropLast.reverse : Nat) : Int) + checkOf l := by
  simp only [checkOf]; omega
theorem check_only {l : List Char} {z : Int} (low : 0 ≤ z) (high : z < 10) (whole : (10 : Int) ∣ ((evens l.dropLast.reverse * 3 + odds l.dropLast.reverse : Nat) : Int) + z) : z = checkOf l := by
  simp only [checkOf]; omega

/-- The seven variables. -/
def seven (s a b c i d t : Value) : Vars | 0 => s | 1 => a | 2 => b | 3 => c | 4 => i | 5 => d | 6 => t | _ => .unbound
section
variable {s a b c i d t v : Value}
theorem seven_of : Vars.of #[s] = seven s .unbound .unbound .unbound .unbound .unbound .unbound := by funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | n + 7 => simp [Vars.of, seven]
theorem seven_1 : (seven s a b c i d t).set 1 v = seven s v b c i d t := by funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | n + 7 => simp [Vars.set, seven]
theorem seven_2 : (seven s a b c i d t).set 2 v = seven s a v c i d t := by funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | n + 7 => simp [Vars.set, seven]
theorem seven_3 : (seven s a b c i d t).set 3 v = seven s a b v i d t := by funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | n + 7 => simp [Vars.set, seven]
theorem seven_4 : (seven s a b c i d t).set 4 v = seven s a b c v d t := by funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | n + 7 => simp [Vars.set, seven]
theorem seven_5 : (seven s a b c i d t).set 5 v = seven s a b c i v t := by funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | n + 7 => simp [Vars.set, seven]
theorem seven_6 : (seven s a b c i d t).set 6 v = seven s a b c i d v := by funext j; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | n + 7 => simp [Vars.set, seven]
end

/-- What is read of the class `int`, wherever something is told. -/
structure IntSeen (A : Life → World → Prop) (c : U) (cd : ClassData) : Prop where
  is : intT = .cls c
  noStr : isCls (.cls c) strT = false
  noType : isCls (.cls c) typeT = false
  noBool : isCls (.cls c) boolT = false
  meta_ : cd.mcls = .unbound
  native : cd.native = false
  cls : ∀ L w, A L w → (rdCls c w).val = cd

section
variable {X : Facts} {T : Dict → Prop} {Easy : Value → Prop} {A : Life → World → Prop} {s : Stock} {F : Frame → Option Vars} {d : Nat}
theorem told_int (G : Ground X T Easy A) {c : U} {cd : ClassData} (H : IntSeen A c cd) {I : World → Prop} : IntClass c cd (Any.Told (fun L w => A L w ∧ I w) s F d) :=
  ⟨H.is, H.noStr, H.noType, H.noBool, H.meta_, H.native, fun _ ⟨_, a, _⟩ => H.cls _ _ a.1, fun _ ⟨e, a, o⟩ => ⟨e, ⟨G.read _ (c.ref ClassData) _ a.1, by rw [show after (rdCls c) _ = _ from Cell.get_state _ _]; exact a.2⟩, o⟩⟩

/-- One turn: the number `k` and the digit `x` are in the variables, and the sum that `k` chooses grows. -/
theorem told_turn (G : Ground X T Easy A) {c : U} {cd : ClassData} (H : IntSeen A c cd) (D : Digits) {I : World → Prop} (R : Runtime X T Easy fun L w => A L w ∧ I w) {fr : Frame} {gl bu : U} (fg : fr.globals = gl) (fb : fr.builtins = bu) {n : Nm}
    (int_ : X.Finds gl bu n (.cls c)) (slots : 6 < fr.code.info.slotNames.size) {p : Nat → Nat} {v : Nat → String} {l1 l2 l3 : Array Nat} {b1 b2 b3 : Bool} {x : Char} (digit : x.isDigit = true) {s0 c0 t0 : Value} {a b : Int} {k : Nat} :
    Does (Any.Told (fun L w => A L w ∧ I w) s (opened F fr (seven s0 (.int a) (.int b) c0 (.int k) (mkText (String.singleton x)) t0)) (d + 1))
      (execFrom fr (.mk #[.ite (.cmp (p 7) (.bin (p 8) .mod (.loc 4 (v 4) (p 9)) (.const (.int 2))) #[(.eq, .const (.int 0))])
        (.mk #[.aug (.loc 2) .add (.call (p 10) (.glob n (p 11)) #[.loc 5 (v 5) (p 12)]) (p 13)] l1 b1)
        (.mk #[.aug (.loc 1) .add (.call (p 14) (.glob n (p 15)) #[.loc 5 (v 5) (p 16)]) (p 17)] l2 b2)] l3 b3) 0) .next
      (Any.Told (fun L w => A L w ∧ I w) s (opened F fr (seven s0 (.int (a + if k % 2 = 0 then 0 else worth x)) (.int (b + if k % 2 = 0 then worth x else 0)) c0 (.int k) (mkText (String.singleton x)) t0)) (d + 1)) := by
  let P (σ : Vars) := Any.Told (fun L w => A L w ∧ I w) s (opened F fr σ) (d + 1)
  have calls (σ) : Calls fr (P σ) := calls_iff.2 (Any.held_calls R (Any.on_ F fr σ))
  have slot := locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))
  have small (n : Int) : X.quiet s.isList s.isDict (.int n) := .small rfl
  have even : ((k : Int).fmod 2 = 0) ↔ k % 2 = 0 := by rw [Int.fmod_eq_emod_of_nonneg _ (by omega)]; omega
  have number (q1 q2 q3 : Nat) (σ : Vars) (five : σ 5 = mkText (String.singleton x)) : Does (P σ) (quick evalB fr (.call q1 (.glob n q2) #[.loc 5 (v 5) q3])) (.int (worth x : Nat)) (P σ) := by
    have arg : Does (P σ) (quick evalB fr (.loc 5 (v 5) q3)) (σ 5) (P σ) := does_loc slot (by omega) (by rw [five]; unfold mkText; split <;> nofun)
    rw [five] at arg
    have := does_int (p := q1) D (told_int G H) (calls σ) digit (does_glob (p := q2) rfl (named_iff.2 (Any.held_named R fg fb int_))) arg
    rw [eval.eq_1] at this; exact this
  refine does_only (calls _).toStill nofun ?_
  refine does_if (calls _).toStill (does_cmp (x := (k : Int).fmod 2) (y := 0) rfl
    (does_div (op := .mod) rfl (by decide) (calls _).toStill (does_loc slot (by omega) nofun) (does_const _)) (does_const _)) ?_
  have test : intTest .eq ((k : Int).fmod 2) 0 = decide (k % 2 = 0) := by simp only [intTest, ← even]; rfl
  rw [test]
  by_cases e : k % 2 = 0
  · simp only [e, decide_true, ↓reduceIte, Int.add_zero, Int.natCast_zero]
    refine does_only (calls _).toStill nofun ?_
    refine does_aug slot (by omega) (.inl rfl) rfl (number _ _ _ _ rfl) ?_
    have := does_setInt slot (σ := seven s0 (.int a) (.int b) c0 (.int k) (mkText (String.singleton x)) t0) (i := 2) (b + (worth x : Nat)) (by omega) rfl (small _)
    rw [seven_2] at this; exact this
  · simp only [e, decide_false, ↓reduceIte, Int.add_zero, Bool.false_eq_true, Int.natCast_zero]
    refine does_only (calls _).toStill nofun ?_
    refine does_aug slot (by omega) (.inl rfl) rfl (number _ _ _ _ rfl) ?_
    have := does_setInt slot (σ := seven s0 (.int a) (.int b) c0 (.int k) (mkText (String.singleton x)) t0) (i := 1) (a + (worth x : Nat)) (by omega) rfl (small _)
    rw [seven_1] at this; exact this

/-- The number and the character that the loop has given last, after `k` turns. -/
def lastNumber : Nat → Value | 0 => .unbound | k + 1 => .int k
def lastChar (l : List Char) : Nat → Value | 0 => .unbound | k + 1 => mkText (String.singleton (l.getD k ' '))
theorem last_char {l : List Char} {k : Nat} (lt : k < l.length) : lastChar l (k + 1) = mkText (String.singleton l[k]) := by simp [lastChar, List.getD, lt]

/-- **From the loop to the `return`**: `c` has the text, both sums are 0. -/
theorem told_sums (G : Ground X T Easy A) (N : NewTurns X T Easy A) {ic ec : U} {icd ecd : ClassData} {new init : U} {newD initD : NFn} {m : Nat} (Hi : IntSeen A ic icd) (He : PlainSeen X A ec ecd new init newD initD m) {cn : String}
    (is : enumT = .cls ec) (makes : newD.fn = enumFn cn) (D : Digits) {fr : Frame} {gl bu : U} (fg : fr.globals = gl) (fb : fr.builtins = bu) {e n : Nm} (enum_ : X.Finds gl bu e (.cls ec)) (int_ : X.Finds gl bu n (.cls ic))
    (slots : 6 < fr.code.info.slotNames.size) {p : Nat → Nat} {v : Nat → String} {l0 l1 l2 l3 l4 : Array Nat} {b0 b1 b2 b3 b4 : Bool} {l : List Char} (digits : ∀ x ∈ l, x.isDigit = true) (more : 3 ≤ s.left) (s0 : Value) :
    ∃ σ : Vars, Does (Any.Told A s (opened F fr (seven s0 (.int 0) (.int 0) (mkText (String.ofList l)) .unbound .unbound .unbound)) (d + 1)) (bodyFrom fr (checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) 2)
      (.int ((10 - ((evens l * 3 + odds l : Nat) : Int) % 10) % 10)) (Any.Told A (s.less 3) (opened F fr σ) (d + 1)) := by
  have R := runtime_of G
  let σ (k : Nat) : Vars := seven s0 (.int (odds (l.take k))) (.int (evens (l.take k))) (mkText (String.ofList l)) (lastNumber k) (lastChar l k) .unbound
  have ascii : Ascii (String.ofList l).toList := by rw [String.toList_ofList]; exact fun x m => by have := digit_bounds (digits x m); omega
  have size : (String.ofList l).toList = l := String.toList_ofList
  have calls (s σ) : Calls fr (Any.Told A s (opened F fr σ) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr σ))
  have slot (s : Stock) := locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))
  refine ⟨(σ l.length).set 6 (.int ((evens l : Int) * 3 + odds l)), ?_⟩
  unfold checkCode
  refine does_body (by simp) (calls _ _).toStill (fun e h => by cases h) ?_ (does_body (B := Any.Told A (s.less 3) (opened F fr ((σ l.length).set 6 (.int ((evens l : Int) * 3 + odds l)))) (d + 1)) (by simp) (calls _ _).toStill (fun e h => by cases h) ?_ ?_)
    (B := Any.Told A (s.less 3) (opened F fr (σ l.length)) (d + 1))
  · refine does_for_iter (B := fun name u t => name = "enumerate" ∧ ∃ i last I, Turns X T Easy A u i textIter last (String.ofList l) I ∧ Any.Told (fun L w => A L w ∧ I (some 0) 0 w) (s.less 3) (opened F fr (σ 0)) (d + 1) t) rfl
      (fun w h => ?_) (fun name u w ⟨a, i, last, I, b, c⟩ => ⟨a, i, last, I, b, Any.held_keeps (fun L => (b.beside _ _).pos L _) w c⟩) ?_ (does_end (by simp))
    · obtain ⟨_, t, run, u, i, last, I, rfl, turns, now⟩ := told_enumerate G N He is makes (F := opened F fr (σ 0)) (Any.on_ F fr _) more ascii (p := p 4)
        (does_glob (p := p 5) rfl (named_iff.2 (Any.held_named R fg fb enum_))) (does_loc (n := v 3) (p := p 6) (slot s) (σ := σ 0) (i := 3) (by omega) (by show mkText _ ≠ _; unfold mkText; split <;> nofun)) w h
      exact ⟨_, _, t, run, rfl, i, last, I, turns, now⟩
    · rintro name u w ⟨-, i, last, I, turns, now⟩
      have R' (q n) := runtime_of (turns.beside q n)
      have calls' (q n σ) : Calls fr (Any.Told (fun L w => A L w ∧ I q n w) (s.less 3) (opened F fr σ) (d + 1)) := calls_iff.2 (Any.held_calls (R' q n) (Any.on_ F fr σ))
      have slot' (q n) := locals_iff.2 (Any.held_locals (R' q n) (s := s.less 3) (F := F) (fr := fr) (d0 := d + 1))
      have light_i (k) : light (lastNumber k) = true := by cases k <;> rfl
      have light_d (k) : light (lastChar l k) = true := by cases k; rfl; exact light_text _
      have all := counted_rule (fr := fr) (p := p 2) (g := .seq (p 3) #[.loc 4, .loc 5] none) (name' := name) (body := .mk #[.ite (.cmp (p 7) (.bin (p 8) .mod (.loc 4 (v 4) (p 9)) (.const (.int 2))) #[(.eq, .const (.int 0))])
          (.mk #[.aug (.loc 2) .add (.call (p 10) (.glob n (p 11)) #[.loc 5 (v 5) (p 12)]) (p 13)] l1 b1)
          (.mk #[.aug (.loc 1) .add (.call (p 14) (.glob n (p 15)) #[.loc 5 (v 5) (p 16)]) (p 17)] l2 b2)] l3 b3) (fun _ => False)
        (P := fun k q n => Any.Told (fun L w => A L w ∧ I q n w) (s.less 3) (opened F fr (σ k)) (d + 1))
        (J := fun k => Any.Told (fun L w => A L w ∧ I (some (k + 1)) (k + 1) w) (s.less 3) (opened F fr (seven s0 (.int (odds (l.take k))) (.int (evens (l.take k))) (mkText (String.ofList l)) (.int k) (lastChar l (k + 1)) .unbound)) (d + 1))
        (fun k => told_counted turns.counted _ _ _) ascii (fun k q n => (calls' _ _ _).toStill) ?_ ?_ w now
      · rcases all with ⟨u, run, h⟩ | h
        · refine ⟨u, run, ?_⟩
          rw [size, told_and] at h; exact h.1
        · exact h.elim
      · intro k lt
        rw [size] at lt
        refine does_assign_pair (Any.held_keeps fun L => (turns.beside _ _).pos L _) (does_setLoc (slot' _ _) _ (by omega) (light_i k) (.small rfl)) ?_
        have := does_setLoc (slot' (some (k + 1)) (k + 1)) (i := 5) (σ := (σ k).set 4 (.int k)) (mkText (String.singleton (String.ofList l).toList[k])) (by omega) (light_d k) (.small (light_text _))
        simp only [σ, seven_4, seven_5] at this ⊢
        simp only [last_char lt, size] at this ⊢
        exact this
      · intro k lt w h
        rw [size] at lt
        have step := told_turn G Hi D (R' (some (k + 1)) (k + 1)) fg fb int_ slots (p := p) (v := v) (l1 := l1) (l2 := l2) (l3 := l3) (b1 := b1) (b2 := b2) (b3 := b3) (digits l[k] (List.getElem_mem lt)) (s := s.less 3) (F := F) (d := d)
          (s0 := s0) (c0 := mkText (String.ofList l)) (t0 := .unbound) (a := odds (l.take k)) (b := evens (l.take k)) (k := k)
        simp only [last_char lt] at h
        obtain ⟨t, run, ht⟩ := step w h
        refine .inl ⟨.next, t, run, .inl rfl, ?_⟩
        have ⟨a, b⟩ := sums_next lt
        simp only [σ, lastNumber, last_char lt, a, b, Int.natCast_add]
        exact ht
  · have full : l.take l.length = l := List.take_length
    let P (σ : Vars) := Any.Told A (s.less 3) (opened F fr σ) (d + 1)
    have two : Does (P (σ l.length)) (quick evalB fr (.loc 2 (v 2) (p 20))) (.int (evens l : Nat)) (P (σ l.length)) := by
      have := does_loc (slot (s.less 3)) (σ := σ l.length) (i := 2) (n := v 2) (p := p 20) (by omega) nofun
      simpa only [σ, seven, full] using this
    have one : Does (P (σ l.length)) (quick evalB fr (.loc 1 (v 1) (p 21))) (.int (odds l : Nat)) (P (σ l.length)) := by
      have := does_loc (slot (s.less 3)) (σ := σ l.length) (i := 1) (n := v 1) (p := p 21) (by omega) nofun
      simpa only [σ, seven, full] using this
    have product : Does (P (σ l.length)) (quick evalB fr (.bin (p 19) .mult (.loc 2 (v 2) (p 20)) (.const (.int 3)))) (.int ((evens l : Int) * 3)) (P (σ l.length)) := does_arith (op := .mult) rfl two (does_const _)
    exact does_assign_arith (op := .add) rfl product one (does_setInt (slot (s.less 3)) (σ := σ l.length) (i := 6) ((evens l : Int) * 3 + odds l) (by omega) rfl (.small rfl))
  · refine does_return (by simp) rfl (calls _ _).toStill (calls _ _).toStill ?_
    let Q := Any.Told A (s.less 3) (opened F fr ((σ l.length).set 6 (.int ((evens l : Int) * 3 + odds l)))) (d + 1)
    have six : Does Q (quick evalB fr (.loc 6 (v 6) (p 25))) (.int ((evens l : Int) * 3 + odds l)) Q :=
      does_loc (slot (s.less 3)) (σ := (σ l.length).set 6 (.int ((evens l : Int) * 3 + odds l))) (i := 6) (n := v 6) (p := p 25) (by omega) nofun
    have inner : Does Q (quick evalB fr (.bin (p 24) .mod (.loc 6 (v 6) (p 25)) (.const (.int 10)))) (.int (divArith .mod ((evens l : Int) * 3 + odds l) 10)) Q := does_div rfl (by decide) (calls _ _).toStill six (does_const _)
    have ten : Does Q (quick evalB fr (.bin (p 23) .sub (.const (.int 10)) (.bin (p 24) .mod (.loc 6 (v 6) (p 25)) (.const (.int 10))))) (.int (intArith .sub 10 (divArith .mod ((evens l : Int) * 3 + odds l) 10))) Q :=
      does_arith rfl (does_const _) inner
    have this : Does Q (quick evalB fr (.bin (p 22) .mod (.bin (p 23) .sub (.const (.int 10)) (.bin (p 24) .mod (.loc 6 (v 6) (p 25)) (.const (.int 10)))) (.const (.int 10)))) (.int (divArith .mod (intArith .sub 10 (divArith .mod ((evens l : Int) * 3 + odds l) 10)) 10)) Q :=
      does_div rfl (by decide) (calls _ _).toStill ten (does_const _)
    have eq : divArith .mod (intArith .sub 10 (divArith .mod ((evens l : Int) * 3 + odds l) 10)) 10 = (10 - ((evens l * 3 + odds l : Nat) : Int) % 10) % 10 := by
      simp only [divArith, intArith, Int.fmod_eq_emod_of_nonneg _ (show (0 : Int) ≤ 10 by decide), Int.natCast_add, Int.natCast_mul]; rfl
    rw [eq] at this; exact this

/-- What the constants of a slice give: nothing changes. -/
theorem view_const (fr : Frame) (v : Value) (w : World) : view (eval fr (.const v)) w = .ok v w := by rw [eval.eq_1, evalB.eq_def]; exact view_pure v w
/-- `o[a:b:c]` with constants, from a world: the item is asked for where the position is set. -/
theorem slice_at {fr : Frame} {p : Nat} {o : LeanPython.VM.E} {v x y z : Value} {w t : World} (obj : view (quick evalB fr o) w = .ok v t) :
    view (quick evalB fr (.sub p o (.slice (.const x) (.const y) (.const z)))) w = view (getitem v (.slice x y z)) (after (setPos p) t) := by
  have made : view (quick evalB fr (.slice (.const x) (.const y) (.const z))) t = .ok (.slice x y z) t := by
    show view (evalB fr _) t = _
    rw [evalB.eq_def]; simp only; rw [evalRare.eq_def]
    simp only [view_bind, view_const, End.next, view_pure]
  show view (evalB fr _) w = _
  rw [evalB.eq_def]
  simp only [view_bind, obj, made, End.next, view_lift (setPos p)]

/-- **`checksum(x)`, the whole call, for every text `x` of at least two digits.** Its outcome is a function of two answers of the memory, **each in the world where the question is put**: the first one in `sliceAsks f #[x] w`, which is computed from the world `w` of the call, the
second one right after the first (`allowed`). Nothing says that the two agree, nor what they are.

- Both yes: the check digit of `x` (`checkOf`), and the caller has what it had; three objects fewer can be made (the iterator and its cells).
- One no: a new instance of `MemoryError` comes to the caller, whose memory is as it was but for that exception. -/
theorem checksum_call (G : Ground X T Easy A) (N : NewTurns X T Easy A) (B : Backward) (D : Digits) (asks : ∀ L n, Keeps (A L) (sizeOk.tryRoom n)) {ic ec me : U} {icd ecd : ClassData} {new init : U} {newD initD : NFn} {m : Nat}
    (Hi : IntSeen A ic icd) (He : PlainSeen X A ec ecd new init newD initD m) {cn : String} (is : enumT = .cls ec) (makes : newD.fn = enumFn cn) (error : excT "MemoryError" = .cls me) (mild : X.mild me)
    {f : U} {fd : FuncData} {e n : Nm} {p : Nat → Nat} {v : Nat → String} {l0 l1 l2 l3 l4 : Array Nat} {b0 b1 b2 b3 b4 : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 1) (slots : 6 < fd.code.info.slotNames.size)
    (code : fd.code.body = checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) (enum_ : X.Finds fd.globals fd.builtins e (.cls ec)) (int_ : X.Finds fd.globals fd.builtins n (.cls ic)) (room : d < X.limit) (more : 3 ≤ s.left)
    {x : String} (digits : ∀ c ∈ x.toList, c.isDigit = true) (two : 2 ≤ x.toList.length) (fits : Ref.Fits x) (w : World) (hw : Any.Told A s F d w) :
    if allowed x.toList.length (sliceAsks f #[mkText x] w) then ∃ t, view (callFunc f #[mkText x] #[]) w = .ok (.int (checkOf x.toList)) t ∧ Any.Told A (s.less 3) F d t
    else ∃ t, view (callFunc f #[mkText x] #[]) w = .err t ∧ Thrown (fun s => Any.Told A s F d) (s.less 1) me #[] (raised t) (after takeErr t) := by
  have R := runtime_of G
  have ascii : Ascii x.toList := fun c m => by have := digit_bounds (digits c m); omega
  have fit : ∀ u ∈ #[mkText x], X.quiet s.isList s.isDict u := Any.one_fit (.small (light_text x))
  let fr := frameOf f #[mkText x] w
  let b := begun f #[mkText x] w
  let none6 (u : Value) : Vars := seven (mkText x) (.int 0) (.int 0) u .unbound .unbound .unbound
  -- the two first statements, from the world where the body begins
  have start (no : F fr = none) (fc : fr.code = fd.code) (told : Any.Told A s (opened F fr (Vars.of #[mkText x])) (d + 1) b) :
      if allowed x.toList.length (sliceAsks f #[mkText x] w) then
        ∃ t, view (bodyFrom fr (checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) 0) b = view (bodyFrom fr (checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) 2) t ∧
          Any.Told A s (opened F fr (none6 (mkText (String.ofList x.toList.dropLast.reverse)))) (d + 1) t
      else ∃ t, view (bodyFrom fr (checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) 0) b = .err t ∧ Thrown (fun s => Any.Told A s (opened F fr (none6 .unbound)) (d + 1)) s me #[] (raised t) (after takeErr t) := by
    have calls (σ) : Calls fr (Any.Told A s (opened F fr σ) (d + 1)) := calls_iff.2 (Any.held_calls R (Any.on_ F fr σ))
    have slot := locals_iff.2 (Any.held_locals R (s := s) (F := F) (fr := fr) (d0 := d + 1))
    have many : 6 < fr.code.info.slotNames.size := by rw [fc]; exact slots
    have cb : fr.code.body = checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4 := by rw [fc]; exact code
    rw [seven_of] at told
    have h0 := (calls _).pos_keeps l0[0]! _ ((calls _).quiet_keeps _ told)
    have one : Does (Any.Told A s (opened F fr (seven (mkText x) .unbound .unbound .unbound .unbound .unbound .unbound)) (d + 1)) (execB fr (.assign #[.loc 1, .loc 2] (.const (.int 0)))) .next (Any.Told A s (opened F fr (none6 .unbound)) (d + 1)) := by
      refine does_assign_both (does_const _) (calls _).toStill (does_setLoc slot _ (by omega) rfl (.small rfl)) ?_
      have := does_setLoc slot (σ := (seven (mkText x) .unbound .unbound .unbound .unbound .unbound .unbound).set 1 (.int 0)) (i := 2) (.int 0) (by omega) rfl (.small rfl)
      simp only [seven_1, seven_2] at this ⊢; exact this
    obtain ⟨t1, run1, h1⟩ := one _ h0
    have h2 := (calls _).pos_keeps l0[1]! _ ((calls _).quiet_keeps _ h1)
    have text_ : (mkText x) ≠ .unbound := by unfold mkText; split <;> nofun
    obtain ⟨t2, run2, h3⟩ := does_loc slot (σ := none6 .unbound) (i := 0) (n := v 0) (p := p 1) (by omega) text_ _ h2
    have h4 := (calls _).pos_keeps (p 0) _ h3
    have here : sliceAsks f #[mkText x] w = after (setPos (p 0)) t2 := by
      show secondAsks fr b = _
      unfold secondAsks; rw [cb]
      show after (setPos (p 0)) (leads (view (quick evalB fr (.loc 0 (v 0) (p 1))) (stands l0[1]! (leads (view (execB fr (.assign #[.loc 1, .loc 2] (.const (.int 0)))) (stands l0[0]! b)) (stands l0[0]! b)))) _) = _
      rw [show view (execB fr (.assign #[.loc 1, .loc 2] (.const (.int 0)))) (stands l0[0]! b) = _ from run1]
      show after (setPos (p 0)) (leads (view (quick evalB fr (.loc 0 (v 0) (p 1))) (stands l0[1]! t1)) _) = _
      rw [show view (quick evalB fr (.loc 0 (v 0) (p 1))) (stands l0[1]! t1) = _ from run2]
      rfl
    have next1 : view (bodyFrom fr (checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) 0) b = view (bodyFrom fr (checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) 1) t1 :=
      body_next fr _ _ _ 0 (by simp) b _ t1 (fun e h => by cases h) (says_of attending _ _ ((calls _).quiet _ told)) run1
    have item := told_sliced (F := opened F fr (none6 .unbound)) (d := d + 1) G B error (by omega) (fun n => Any.held_keeps fun L => asks L n) ascii two fits _ h4
    have cut := slice_at (p := p 0) (x := .int (-2)) (y := .none) (z := .int (-1)) run2
    rw [here, next1]
    split <;> rename_i yes
    · rw [ite_eq_left yes] at item
      obtain ⟨t3, run3, h5⟩ := item
      have h6 := (calls _).quiet_keeps _ h5
      obtain ⟨t4, run4, h7⟩ := does_setLoc slot (σ := none6 .unbound) (i := 3) (mkText (String.ofList x.toList.dropLast.reverse)) (by omega) rfl (.small (light_text _)) _ h6
      refine ⟨t4, body_next fr _ _ _ 1 (by simp) t1 _ t4 (fun e h => by cases h) (says_of attending _ _ ((calls _).quiet _ h1)) ?_, by simpa only [none6, seven_3] using h7⟩
      refine (assign_eq fr 3 _ _ _ _ _ (fun _ _ _ _ h => by cases h) (cut.trans run3) (says_of attending _ _ ((calls _).quiet _ h5))).trans ?_
      simp only [view_bind, run4, End.next, view_pure]
    · rw [ite_eq_right yes] at item
      obtain ⟨t3, run3, h5⟩ := item
      obtain ⟨t4, run4, h6⟩ := raised_assign (fr := fr) (i := 3) (e := .sub (p 0) (.loc 0 (v 0) (p 1)) (.slice (.const (.int (-2))) (.const .none) (.const (.int (-1))))) (A := (· = after (setPos l0[1]!) (after attending t1))) (X := fun e u => Thrown (fun s => Any.Told A s (opened F fr (none6 .unbound)) (d + 1)) s me #[] e u) (fun _ _ _ _ h => by cases h)
        (fun _ h => by subst h; exact ⟨t3, cut.trans run3, h5⟩) _ rfl
      exact ⟨t4, body_err fr _ _ _ 1 (by simp) t1 _ t4 (fun e h => by cases h) (says_of attending _ _ ((calls _).quiet _ h1)) run4, h6⟩
  split <;> rename_i yes
  · refine told_goes_at (args := #[mkText x]) (o := some (.int (checkOf x.toList))) (ve := me) (given := #[]) R fn usual fit room nofun w hw (fun no fc fg fb told => ?_) w rfl
    have h := start no fc told
    rw [ite_eq_left yes] at h
    obtain ⟨t, same, ht⟩ := h
    obtain ⟨σ, rest⟩ := told_sums (F := F) (d := d) (fr := fr) G N Hi He is makes D fg fb enum_ int_ (by rw [fc]; exact slots) (p := p) (v := v) (l0 := l0) (l1 := l1) (l2 := l2) (l3 := l3) (l4 := l4) (b0 := b0) (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4)
      (l := x.toList.dropLast.reverse) (fun c m => digits c (List.mem_of_mem_take (List.dropLast_eq_take ▸ List.mem_reverse.1 m))) more (mkText x)
    refine ⟨σ, ?_⟩
    rintro _ rfl
    obtain ⟨u, run, hu⟩ := rest t ht
    exact ⟨u, by rw [fc, code]; exact same.trans run, hu⟩
  · refine told_goes_at (args := #[mkText x]) (o := none) (ve := me) (given := #[]) R fn usual fit room (fun _ => ⟨by omega, mild⟩) w hw (fun no fc fg fb told => ?_) w rfl
    have h := start no fc told
    rw [ite_eq_right yes] at h
    obtain ⟨t, run, ht⟩ := h
    refine ⟨none6 .unbound, ?_⟩
    rintro _ rfl
    exact ⟨t, by rw [fc, code]; exact run, ht⟩

/-- **From 2 to 524289 digits, the call gives the check digit**: nothing is supposed of what the memory would answer, since the slice asks nothing of this size. A corollary of `checksum_call`. -/
theorem checksum_few (G : Ground X T Easy A) (N : NewTurns X T Easy A) (B : Backward) (D : Digits) (asks : ∀ L n, Keeps (A L) (sizeOk.tryRoom n)) {ic ec me : U} {icd ecd : ClassData} {new init : U} {newD initD : NFn} {m : Nat}
    (Hi : IntSeen A ic icd) (He : PlainSeen X A ec ecd new init newD initD m) {cn : String} (is : enumT = .cls ec) (makes : newD.fn = enumFn cn) (error : excT "MemoryError" = .cls me) (mild : X.mild me)
    {f : U} {fd : FuncData} {e n : Nm} {p : Nat → Nat} {v : Nat → String} {l0 l1 l2 l3 l4 : Array Nat} {b0 b1 b2 b3 b4 : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 1) (slots : 6 < fd.code.info.slotNames.size)
    (code : fd.code.body = checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) (enum_ : X.Finds fd.globals fd.builtins e (.cls ec)) (int_ : X.Finds fd.globals fd.builtins n (.cls ic)) (room : d < X.limit) (more : 3 ≤ s.left)
    {x : String} (digits : ∀ c ∈ x.toList, c.isDigit = true) (two : 2 ≤ x.toList.length) (few : x.toList.length ≤ 524289) :
    Does (Any.Told A s F d) (callFunc f #[mkText x] #[]) (.int (checkOf x.toList)) (Any.Told A (s.less 3) F d) := by
  intro w hw
  have ascii : Ascii x.toList := fun c m => by have := digit_bounds (digits c m); omega
  have fits : Ref.Fits x := by unfold Ref.Fits; rw [ascii.length]; rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h] <;> omega
  have all := checksum_call G N B D asks Hi He is makes error mild fn usual slots code enum_ int_ room more digits two fits w hw
  rwa [ite_eq_left (allowed_few few _)] at all
/-- **From 17179869186 digits on, the call ends with a `MemoryError`**, whatever the memory would answer: the second question is over the cap. So no hypothesis makes the call give a number for every text. -/
theorem checksum_huge (G : Ground X T Easy A) (N : NewTurns X T Easy A) (B : Backward) (D : Digits) (asks : ∀ L n, Keeps (A L) (sizeOk.tryRoom n)) {ic ec me : U} {icd ecd : ClassData} {new init : U} {newD initD : NFn} {m : Nat}
    (Hi : IntSeen A ic icd) (He : PlainSeen X A ec ecd new init newD initD m) {cn : String} (is : enumT = .cls ec) (makes : newD.fn = enumFn cn) (error : excT "MemoryError" = .cls me) (mild : X.mild me)
    {f : U} {fd : FuncData} {e n : Nm} {p : Nat → Nat} {v : Nat → String} {l0 l1 l2 l3 l4 : Array Nat} {b0 b1 b2 b3 b4 : Bool} (fn : X.funcs f = some fd) (usual : Usual fd.code.info 1) (slots : 6 < fd.code.info.slotNames.size)
    (code : fd.code.body = checkCode e n p v l0 l1 l2 l3 l4 b0 b1 b2 b3 b4) (enum_ : X.Finds fd.globals fd.builtins e (.cls ec)) (int_ : X.Finds fd.globals fd.builtins n (.cls ic)) (room : d < X.limit) (more : 3 ≤ s.left)
    {x : String} (digits : ∀ c ∈ x.toList, c.isDigit = true) (huge : 17179869186 ≤ x.toList.length) (fits : Ref.Fits x) :
    Raised (Any.Told A s F d) (callFunc f #[mkText x] #[]) fun e t => Thrown (fun s => Any.Told A s F d) (s.less 1) me #[] e t := by
  intro w hw
  have all := checksum_call G N B D asks Hi He is makes error mild fn usual slots code enum_ int_ room more digits (by omega) fits w hw
  rwa [allowed_huge huge, ite_eq_right (by decide)] at all
end
end LeanPython.VM.Kernel
