/- `str` and `bytes` methods, `%` formatting and `str.format`. -/
import LeanPython.VM.Codec
import LeanPython.VM.Unicode
set_option autoImplicit false

namespace LeanPython.VM

/-- Register a method taking between `lo` and `hi` arguments besides `self`; keywords in
`names` are moved to their position. `self` is passed as its builtin value. -/
def regN (c : Value) (name : String) (lo hi : Nat) (f : Array Value → M Value) (names : List String := []) : BaseIO Unit :=
  let f := if isCls c strT && !pointwise.contains name then fun a => if anyWide a then swapped a f else f a else f
  regRaw c name fun a kw => do
    if a.isEmpty then typeError s!"unbound method {name}() needs an argument"
    let mut a := a.modify 0 Value.prim
    let given := a.size - 1
    let bad := !kw.isEmpty || given < lo || given > hi
    let cn ← if bad then clsName c else pure ""
    if name.startsWith "__" && names.isEmpty && bad then slotArgs cn name given !kw.isEmpty
    namedOnce kw s!"{name}()"
    for (k, v) in kw do
      match names.idxOf? k with
      | some i =>
        while a.size ≤ i + 1 do a := a.push .unbound
        a := a.set! (i + 1) v
      | none => typeError (if names.isEmpty then s!"{cn}.{name}() takes no keyword arguments" else s!"{name}() got an unexpected keyword argument '{k}'")
    if a.size - 1 < lo || given > hi then
      if lo == hi then
        typeError (if lo == 0 then s!"{cn}.{name}() takes no arguments ({given} given)" else if lo == 1 then s!"{cn}.{name}() takes exactly one argument ({given} given)" else s!"{name} expected {lo} arguments, got {given}")
      else if ["find", "rfind", "index", "rindex", "count", "startswith", "endswith"].contains name then
        typeError s!"{name}() takes at {if given > hi then s!"most {hi}" else s!"least {lo}"} argument{if (if given > hi then hi else lo) == 1 then "" else "s"} ({given} given)"
      else typeError s!"{name} expected at {if given > hi then s!"most {hi}" else s!"least {lo}"} argument{if (if given > hi then hi else lo) == 1 then "" else "s"}, got {given}"
    f a

/-- Optional argument: absent, unset or the default. -/
def opt (a : Array Value) (i : Nat) (d : Value := .none) : Value :=
  match a[i]? with | none | some .unbound => d | some v => v

/-- The type of a wrong argument, as `_PyArg_BadArgument` says it. -/
def argTypeName (v : Value) : BaseIO String := do if v matches .none then return "None" else typeName v
def strArg (v : Value) (what : String) : M String := do
  match v.prim with
  | .str s | .wide s => return s
  | _ => typeError s!"{what} must be str, not {← typeName v}"

/-- Clamp optional `start`/`end` arguments as slices do. -/
def span (a : Array Value) (i n : Nat) : M (Nat × Nat) := do
  let (s, _, _) ← sliceSpan (opt a i) .none .none n
  let (_, _, e) ← sliceSpan .none (opt a (i + 1)) .none n
  return (s.toNat, e)

def subStr (s : String) (lo hi : Nat) : BaseIO String :=
  if hasEsc s then let p := points s; return if lo == 0 && hi ≥ p.size then s else spell (p.extract lo hi).toList else
  if lo == 0 && hi ≥ s.length then return s else strPart s lo (min hi s.length)

/-- Offset of the last occurrence of `p` in `s` starting at `i` or before. -/
def rfindBytes (s p : ByteArray) (i : Nat) : Option Nat :=
  if p.size > 16 && p.size ≤ s.size then
    let e := min (i + p.size) s.size
    let rev (b : ByteArray) : ByteArray := pickBytes b (b.size - 1) (-1) b.size
    (findBytes (rev (s.extract 0 e)) (rev p) 0).map (e - p.size - ·)
  else lastAt s p i

/-- Offset of the first occurrence of `p` in the bytes `lo` to `hi` of `s`, without copying them. -/
@[extern c inline "({ \n%:ifdef __APPLE__\nextern size_t lp_memmem(size_t, size_t, size_t, size_t);\n%:define LP_MEMMEM(a, b, c, d) ((void*)lp_memmem((size_t)(a), b, (size_t)(c), d))\n%:else\nextern void* memmem(const void*, size_t, const void*, size_t);\n%:define LP_MEMMEM memmem\n%:endif\n const char* a_ = lean_string_cstr(#1); void* r_ = LP_MEMMEM(a_ + #3, #4 - #3, lean_string_cstr(#2), lean_string_size(#2) - 1); r_ ? (size_t)((char*)r_ - a_) : (size_t)-1; })"]
private opaque strmem (s p : @& String) (lo hi : USize) :
    { r : USize // ∀ i j, Ref.Fits s → Ref.IsOffset s i lo → Ref.IsOffset s j hi → i ≤ j → Ref.Found s (Ref.find s p i j) r } :=
  ⟨Ref.findAt s p lo hi, fun _ _ f a b _ => Ref.findAt_ok f a b⟩
/-- Character index of `p` in `s[lo:hi]`, the first or the last, as the reference says. -/
def strFindAt (s p : String) (lo hi : Nat) (right : Bool) : BaseIO { r : Option Nat //
    Ref.Fits s → r = if lo ≤ min hi s.length then (if right then Ref.rfind s p lo (min hi s.length) else Ref.find s p lo (min hi s.length)) else none } := do
  let e := min hi s.length
  if h : lo > e then return ⟨none, fun _ => by rw [ite_eq_right (Nat.not_le_of_gt h)]⟩ else
  let a ← offsetOf s lo
  let b ← offsetPast s lo a (e - lo)
  have oa (f : Ref.Fits s) : Ref.IsOffset s lo a.1 := by
    have x := a.2 f
    have q : min lo s.length = lo := by omega
    generalize a.1 = a at *; rwa [q] at x
  have ob (f : Ref.Fits s) : Ref.IsOffset s e b.1 := by
    have x := b.2 f
    have q : min (lo + (e - lo)) s.length = e := by omega
    generalize b.1 = b at *; rwa [q] at x
  have le : lo ≤ e := Nat.le_of_not_gt h
  let r : { r : USize // Ref.Fits s → Ref.Found s (if right then Ref.rfind s p lo e else Ref.find s p lo e) r } :=
    if c : right = true then
      ⟨textLast s p a.1 b.1, fun f => by rw [ite_eq_left c]; exact textLast_eq f (oa f) (ob f) le⟩
    else ⟨(strmem s p a.1 b.1).1, fun f => by rw [ite_eq_right c]; exact (strmem s p a.1 b.1).2 lo e f (oa f) (ob f) le⟩
  have is (f : Ref.Fits s) : (r.1 = 0 - 1 ∧ (if right then Ref.rfind s p lo e else Ref.find s p lo e) = none) ∨
      ∃ k, (if right then Ref.rfind s p lo e else Ref.find s p lo e) = some k ∧ lo ≤ k ∧ k ≤ e ∧ Ref.IsOffset s k r.1 ∧ r.1 ≠ 0 - 1 := by
    rcases Ref.Found.cases f (r.2 f) with w | ⟨k, w, o, n⟩
    · exact .inl w
    · have l : lo ≤ k ∧ k ≤ e := by
        cases right with
        | true => exact Ref.rfind_le (by simpa using w)
        | false => exact Ref.find_le (by simpa using w)
      exact .inr ⟨k, w, l.1, l.2, o, n⟩
  if n : r.1 = 0 - 1 then return ⟨none, fun f => by
    rw [ite_eq_left le]
    rcases is f with ⟨_, w⟩ | ⟨k, _, _, _, _, w⟩
    · exact w.symm
    · exact absurd n w⟩ else
  return ⟨some (if isAsciiS s then r.1.toNat else if right then e - (charsIn s r.1 b.1).toNat else lo + (charsIn s a.1 r.1).toNat), fun f => by
    rw [ite_eq_left le]
    rcases is f with ⟨w, _⟩ | ⟨k, w, l, l', o, _⟩
    · exact absurd w n
    · refine Eq.trans ?_ w.symm
      congr 1
      by_cases c : isAsciiS s = true
      · rw [ite_eq_left c]
        have x := (Ref.isOffset_ascii f (by simpa [isAsciiS] using c) (i := k) (by omega)).2
        have z := Ref.toNat_toUSize (n := k) (by have := Ref.length_le s; have := f.lt; omega)
        rw [o.2, ← x, z]
      · rw [ite_eq_right c]
        split
        · rw [charsIn_eq f o (ob f) l']; omega
        · rw [charsIn_eq f (oa f) o l]; omega⟩
@[inline] def strFind (s p : String) (lo hi : Nat) (right : Bool) : BaseIO (Option Nat) := return (← strFindAt s p lo hi right).1

/-- The offset where `s[lo:hi]` begins, and where it ends; behind that end when `lo > hi`. For `startswith` and `endswith`: `begins_span`, `ends_span`. -/
abbrev From (s : String) (lo hi : Nat) := { a : USize // (lo > hi → a = 1) ∧ (Ref.Fits s → lo ≤ hi → hi ≤ s.length → Ref.IsOffset s lo a) }
abbrev To (s : String) (lo hi : Nat) := { b : USize // (lo > hi → b = 0) ∧ (Ref.Fits s → lo ≤ hi → hi ≤ s.length → Ref.IsOffset s hi b) }
@[inline] def spanFrom (s : String) (lo hi : Nat) : BaseIO (From s lo hi) := do
  if h : lo > hi then return ⟨1, fun _ => rfl, fun _ l => absurd h (Nat.not_lt_of_le l)⟩ else
  if z : lo = 0 then return ⟨0, fun g => absurd g h, fun _ _ _ => z ▸ Ref.isOffset_zero s⟩ else
  let a ← offsetOf s lo
  return ⟨a.1, fun g => absurd g h, fun f _ l => by
    have x := a.2 f
    have q : min lo s.length = lo := by omega
    generalize a.1 = a at *; rwa [q] at x⟩
@[inline] def spanTo (s : String) (lo hi : Nat) (a : From s lo hi) : BaseIO (To s lo hi) := do
  if h : lo > hi then return ⟨0, fun _ => rfl, fun _ l => absurd h (Nat.not_lt_of_le l)⟩ else
  if z : hi ≥ s.length then return ⟨s.utf8ByteSize.toUSize, fun g => absurd g h, fun f _ l => Nat.le_antisymm l z ▸ Ref.isOffset_end f⟩ else
  let b ← offsetPast s lo ⟨a.1, fun f => by rw [Nat.min_eq_left (by omega)]; exact a.2.2 f (by omega) (by omega)⟩ (hi - lo)
  return ⟨b.1, fun g => absurd g h, fun f _ l => by
    have x := b.2 f
    have q : min (lo + (hi - lo)) s.length = hi := by omega
    generalize b.1 = b at *; rwa [q] at x⟩
theorem begins_span {s : String} {lo hi : Nat} (p : String) (a : From s lo hi) (b : To s lo hi) (f : Ref.Fits s) (l : hi ≤ s.length) :
    textBegins s p a.1 b.1 = Ref.begins s p lo hi := by
  by_cases h : lo > hi
  · rw [a.2.1 h, b.2.1 h, textBegins_none _ _ (USize.lt_iff_toNat_lt.mpr (by simp))]; simp [Ref.begins]; omega
  · exact textBegins_eq (a.2.2 f (Nat.le_of_not_gt h) l) (b.2.2 f (Nat.le_of_not_gt h) l)
theorem ends_span {s : String} {lo hi : Nat} (p : String) (a : From s lo hi) (b : To s lo hi) (f : Ref.Fits s) (l : hi ≤ s.length) :
    textEnds s p a.1 b.1 = Ref.ends s p lo hi := by
  by_cases h : lo > hi
  · rw [a.2.1 h, b.2.1 h, textEnds_none _ _ (USize.lt_iff_toNat_lt.mpr (by simp))]; simp [Ref.ends]; omega
  · exact textEnds_eq (a.2.2 f (Nat.le_of_not_gt h) l) (b.2.2 f (Nat.le_of_not_gt h) l)

-- `count` and `split` go from place to place with the same search. `n` bounds the places: Lean sees that the loop ends, and `maxsplit` is one such bound.
private def countGo (s p : String) (hi m : USize) : Nat → USize → Nat → Nat
  | 0, _, c => c
  | n + 1, a, c => let r := (strmem s p a hi).1; if r = 0 - 1 then c else countGo s p hi m n (r + m) (c + 1)
private theorem countGo_eq {s p : String} {hi : USize} {j : Nat} (f : Ref.Fits s) (b : Ref.IsOffset s j hi) (n i c : Nat) (a : USize) (o : Ref.IsOffset s i a) (l : i ≤ j) :
    countGo s p hi p.utf8ByteSize.toUSize n a c = c + (Ref.places s p n i j).length := by
  induction n generalizing i a c with
  | zero => simp [countGo, Ref.places]
  | succ n ih =>
    simp only [countGo, Ref.places]
    rcases Ref.Found.cases f ((strmem s p a hi).2 i j f o b l) with ⟨r, w⟩ | ⟨k, w, x, ne⟩
    · rw [ite_eq_left r, w]; rfl
    · have g := Ref.find_begins w
      have lj : j ≤ s.length := by rw [← String.length_toList]; exact b.1
      rw [ite_eq_right ne, w, ih _ _ _ (x.after f g lj) (Ref.begins_spec g).1, List.length_cons]; omega
/-- `s.count(p, lo, hi)`, for a `p` that is not empty. -/
def countIn (s p : String) (lo hi : Nat) : BaseIO { r : Nat // Ref.Fits s → r = Ref.occurrences s p lo (min hi s.length) } := do
  let e := min hi s.length
  if h : lo > e then return ⟨0, fun _ => by
    have z : e - lo + 1 = 1 := by omega
    show 0 = (Ref.places s p (e - lo + 1) lo e).length
    rw [z, Ref.places]
    cases w : Ref.find s p lo e with
    | none => rfl
    | some k => have := Ref.find_le w; omega⟩ else
  let a ← spanFrom s lo e
  let b ← spanTo s lo e a
  return ⟨countGo s p b.1 p.utf8ByteSize.toUSize (e - lo + 1) a.1 0, fun f => by
    have l : lo ≤ e := Nat.le_of_not_gt h
    have le : e ≤ s.length := Nat.min_le_right _ _
    rw [countGo_eq f (b.2.2 f l le) _ _ _ _ (a.2.2 f l le) l, Nat.zero_add]; rfl⟩

/-- The text between two offsets of `s`; `asc`: is `s` ASCII? Its characters need not be counted then. -/
@[inline] private def cutIn (s : String) (asc : Bool) (a b : USize) : String := textCut s a b (if asc then b - a else charsIn s a b)
private theorem cutIn_eq {s : String} (f : Ref.Fits s) {i j : Nat} {a b : USize} (x : Ref.IsOffset s i a) (y : Ref.IsOffset s j b) (l : i ≤ j) :
    cutIn s (isAsciiS s) a b = Ref.part s i j := by
  refine textCut_eq x y l ?_
  split
  · rename_i c
    have e : s.length = s.utf8ByteSize := by simpa [isAsciiS] using c
    have lj : j ≤ s.length := by rw [← String.length_toList]; exact y.1
    have g := f.lt
    have u := (Ref.isOffset_ascii f e (i := i) (by omega)).2
    have v := (Ref.isOffset_ascii f e lj).2
    rw [Ref.toNat_toUSize (by omega), ← x.2] at u
    rw [Ref.toNat_toUSize (by omega), ← y.2] at v
    rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega))]; omega
  · exact charsIn_eq f x y l
/-- Where the pieces of `s` are known to have no mark: `s` has none, and the offsets are those of characters. -/
private structure Whole (s : String) (k : Bool) : Prop where
  ok : k = true → Plain s ∧ Ref.Fits s
private abbrev At (s : String) (a : USize) : Prop := Ref.Fits s → ∃ i, i ≤ s.length ∧ Ref.IsOffset s i a
/-- A piece as a value. `k`: `s` has no mark, so neither has the piece. -/
@[inline] private def piece (s : String) (k : Bool) (w : Whole s k) (asc : Bool) (e : asc = isAsciiS s) (a b : USize)
    (h : Ref.Fits s → ∃ i j, i ≤ j ∧ Ref.IsOffset s i a ∧ Ref.IsOffset s j b) : Value :=
  if c : k = true then .str (cutIn s asc a b) (h := by
    subst e
    have ⟨p, f⟩ := w.ok c
    have ⟨i, j, l, x, y⟩ := h f
    rw [cutIn_eq f x y l]; exact p.part i j)
  else mkText (cutIn s asc a b)
private theorem piece_eq {s : String} {k : Bool} (w : Whole s k) {asc : Bool} (e : asc = isAsciiS s) {a b : USize}
    (h : Ref.Fits s → ∃ i j, i ≤ j ∧ Ref.IsOffset s i a ∧ Ref.IsOffset s j b) : piece s k w asc e a b h = mkText (cutIn s asc a b) := by
  unfold piece; split
  · exact (mkText_plain _).symm
  · rfl
private theorem next {s p : String} {a : USize} (o : At s a) (f : Ref.Fits s) (ne : ¬ (strmem s p a s.utf8ByteSize.toUSize).1 = 0 - 1) :
    ∃ i k, i ≤ k ∧ Ref.IsOffset s i a ∧ Ref.IsOffset s k (strmem s p a s.utf8ByteSize.toUSize).1
      ∧ ∃ j, j ≤ s.length ∧ Ref.IsOffset s j ((strmem s p a s.utf8ByteSize.toUSize).1 + p.utf8ByteSize.toUSize) := by
  have ⟨i, l, x⟩ := o f
  rcases Ref.Found.cases f ((strmem s p a s.utf8ByteSize.toUSize).2 i s.length f x (Ref.isOffset_end f) l) with ⟨r, _⟩ | ⟨k, w, y, _⟩
  · exact absurd r ne
  · have g := Ref.find_begins w
    exact ⟨i, k, (Ref.find_le w).1, x, y, k + p.length, (Ref.begins_spec g).1, y.after f g (Nat.le_refl _)⟩
private def splitGo (s p : String) (k : Bool) (w : Whole s k) (asc : Bool) (e : asc = isAsciiS s) (hi m : USize) (eh : hi = s.utf8ByteSize.toUSize) (em : m = p.utf8ByteSize.toUSize) :
    Nat → (a : USize) → At s a → Array Value → Array Value
  | 0, a, o, out => out.push (piece s k w asc e a hi fun f => let ⟨i, l, x⟩ := o f; ⟨i, _, l, x, eh ▸ Ref.isOffset_end f⟩)
  | n + 1, a, o, out =>
    let r := (strmem s p a hi).1
    if z : r = 0 - 1 then out.push (piece s k w asc e a hi fun f => let ⟨i, l, x⟩ := o f; ⟨i, _, l, x, eh ▸ Ref.isOffset_end f⟩)
    else splitGo s p k w asc e hi m eh em n (r + m) (fun f => by subst eh em; have ⟨_, _, _, _, _, q⟩ := next o f z; exact q)
      (out.push (piece s k w asc e a r fun f => by subst eh; have ⟨i, j, l, x, y, _⟩ := next o f z; exact ⟨i, j, l, x, y⟩))
private theorem splitGo_last {s p : String} {k : Bool} {w : Whole s k} {asc : Bool} {e : asc = isAsciiS s} {hi m : USize} {eh : hi = s.utf8ByteSize.toUSize} {em : m = p.utf8ByteSize.toUSize}
    {a : USize} (o : At s a) (out : Array Value) : splitGo s p k w asc e hi m eh em 0 a o out = out.push (mkText (cutIn s asc a hi)) := by
  rw [← piece_eq w e fun f => let ⟨i, l, x⟩ := o f; ⟨i, _, l, x, eh ▸ Ref.isOffset_end f⟩]; rfl
private theorem splitGo_none {s p : String} {k : Bool} {w : Whole s k} {asc : Bool} {e : asc = isAsciiS s} {hi m : USize} {eh : hi = s.utf8ByteSize.toUSize} {em : m = p.utf8ByteSize.toUSize}
    {a : USize} (n : Nat) (o : At s a) (out : Array Value) (z : (strmem s p a hi).1 = 0 - 1) :
    splitGo s p k w asc e hi m eh em (n + 1) a o out = out.push (mkText (cutIn s asc a hi)) := by
  rw [← piece_eq w e fun f => let ⟨i, l, x⟩ := o f; ⟨i, _, l, x, eh ▸ Ref.isOffset_end f⟩]; exact dite_eq_left z
private theorem splitGo_some {s p : String} {k : Bool} {w : Whole s k} {asc : Bool} {e : asc = isAsciiS s} {hi m : USize} {eh : hi = s.utf8ByteSize.toUSize} {em : m = p.utf8ByteSize.toUSize}
    {a : USize} (n : Nat) (o : At s a) (out : Array Value) (z : ¬ (strmem s p a hi).1 = 0 - 1) :
    ∃ o', splitGo s p k w asc e hi m eh em (n + 1) a o out
      = splitGo s p k w asc e hi m eh em n ((strmem s p a hi).1 + m) o' (out.push (mkText (cutIn s asc a (strmem s p a hi).1))) := by
  subst eh em
  refine ⟨fun f => by have ⟨_, _, _, _, _, q⟩ := next o f z; exact q, ?_⟩
  rw [← piece_eq w e fun f => by have ⟨i, j, l, x, y, _⟩ := next o f z; exact ⟨i, j, l, x, y⟩]; exact dite_eq_right z
private theorem splitGo_eq {s p : String} {q : Bool} (w : Whole s q) (f : Ref.Fits s) (n i : Nat) (a : USize) (at_ : At s a) (out : Array Value) (o : Ref.IsOffset s i a) (l : i ≤ s.length) :
    (splitGo s p q w (isAsciiS s) rfl s.utf8ByteSize.toUSize p.utf8ByteSize.toUSize rfl rfl n a at_ out).toList = out.toList ++ (Ref.between s p.length s.length (Ref.places s p n i s.length) i).map mkText := by
  have b := Ref.isOffset_end f
  induction n generalizing i a out with
  | zero => rw [splitGo_last, cutIn_eq f o b l]; simp [Ref.places, Ref.between]
  | succ n ih =>
    simp only [Ref.places]
    rcases Ref.Found.cases f ((strmem s p a s.utf8ByteSize.toUSize).2 i s.length f o b l) with ⟨r, w⟩ | ⟨k, w, x, ne⟩
    · rw [splitGo_none n _ _ r, cutIn_eq f o b l, w]; simp [Ref.between]
    · have g := Ref.find_begins w
      have ⟨o', e⟩ := splitGo_some (w := ‹Whole s q›) (e := rfl) (eh := rfl) (em := rfl) n at_ out ne
      rw [e, w, ih _ _ _ _ (x.after f g (Nat.le_refl _)) (Ref.begins_spec g).1, cutIn_eq f o x (Ref.find_le w).1]
      simp [Ref.between]
/-- `s.split(p, n)`, for a `p` that is not empty; `s.length + 1` is without bound (`Ref.places_all`). -/
@[noinline] def strSplit (s p : String) (n : Nat) : Array Value :=
  splitGo s p (!hasEsc s && decide (Ref.Fits s)) ⟨fun h => by simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_iff] at h; exact ⟨plain_of (by simp [h.1]), h.2⟩⟩
    (isAsciiS s) rfl s.utf8ByteSize.toUSize p.utf8ByteSize.toUSize rfl rfl n 0 (fun _ => ⟨0, Nat.zero_le _, Ref.isOffset_zero s⟩) #[]
theorem strSplit_eq {s : String} (p : String) (n : Nat) (f : Ref.Fits s) : (strSplit s p n).toList = (Ref.split s p n).map mkText := by
  rw [strSplit, splitGo_eq _ f n 0 0 _ _ (Ref.isOffset_zero s) (Nat.zero_le _)]; rfl

partial def countSub (s p : ByteArray) (i acc : Nat) : Nat :=
  match findBytes s p i with
  | some k => countSub s p (k + p.size) (acc + 1)
  | none => acc

initialize Syn.uniFns.set {
  lookup := fun s => Uni.lookup s false
  charName := fun c => Uni.charName c.toNat
  isStart := fun c => Uni.tIdStart.get.has c.toNat
  isCont := fun c => Uni.tIdCont.get.has c.toNat
  nfkc := fun (s : String) => if s.all (fun (c : Char) => decide (c.toNat < 128)) then s else String.ofList ((Uni.normalize true true ((String.chars! s).map (·.toNat))).toList.map Char.ofNat) }

def upperC (c : Char) : String := if c.toNat < 128 then c.toUpper.toString else Uni.mapCase Uni.tUpper.get c
/-- Lower case of one character, when it is a single one. -/
def lowerC (c : Char) : Char :=
  if c.toNat < 128 then c.toLower else let s := Uni.mapCase Uni.tLower.get c; if s.length == 1 then s.front else c
def isLowerC (c : Char) : Bool := if c.toNat < 128 then c.isLower else Uni.lowerP c.toNat
def isUpperC (c : Char) : Bool := if c.toNat < 128 then c.isUpper else Uni.upperP c.toNat
def isTitleC (c : Char) : Bool := c.toNat ≥ 128 && Uni.titleP c.toNat
def isAlphaC (c : Char) : Bool := if c.toNat < 128 then c.isAlpha else Uni.alpha (ordC c)
def identSet : ByteArray := byteSet fun x => (48 ≤ x && x ≤ 57) || (65 ≤ x && x ≤ 90) || (97 ≤ x && x ≤ 122) || x == 95
def isIdentS (s : String) : Bool :=
  if isAsciiS s then let b := s.toUTF8; b.size > 0 && !(48 ≤ b.get! 0 && b.get! 0 ≤ 57) && allClass b identSet else
  match s.toList with
  | [] => false
  | c :: r => (if c.toNat < 128 then c.isAlpha || c == '_' else Uni.tIdStart.get.has c.toNat) &&
    r.all fun c => if c.toNat < 128 then c.isAlphanum || c == '_' else Uni.tIdCont.get.has c.toNat

/-- Lower case; a capital sigma at the end of a word has its own form. -/
def lowerAt (cs : Array Char) (i : Nat) : String :=
  let c := cs[i]!
  if c.toNat < 128 then c.toLower.toString else
  if c.toNat != 0x3A3 then Uni.mapCase Uni.tLower.get c else
  let skip (c : Char) := Uni.tIgnorable.get.has c.toNat
  let cased (c : Char) := isLowerC c || isUpperC c || Uni.tCased.get.has c.toNat
  let before := ((cs.extract 0 i).toList.reverse.dropWhile skip).head?
  let after := ((cs.extract (i + 1) cs.size).toList.dropWhile skip).head?
  if before.any cased && !after.any cased then "\u03c2" else "\u03c3"
private def upTable : ByteArray := byteTable fun b => if 97 ≤ b && b ≤ 122 then b - 32 else b
private def loTable : ByteArray := byteTable fun b => if 65 ≤ b && b ≤ 90 then b + 32 else b
def upperS (s : String) : String := if isAsciiS s then mapText s upTable else s.foldl (fun a c => a ++ upperC c) ""
def lowerS (s : String) : String := if isAsciiS s then mapText s loTable else
  let cs := (String.chars! s)
  (List.range cs.size).foldl (fun a i => a ++ lowerAt cs i) ""

def titleC (c : Char) : String := if c.toNat < 128 then c.toUpper.toString else Uni.mapCase Uni.tTitle.get c
def isCasedC (c : Char) : Bool := isLowerC c || isUpperC c || (c.toNat ≥ 128 && Uni.tCased.get.has c.toNat)
def titleS (s : String) : String :=
  let cs := (String.chars! s)
  ((List.range cs.size).foldl (fun (a, prev) i => ((if prev then a ++ lowerAt cs i else a ++ titleC cs[i]!), isCasedC cs[i]!)) ("", false)).1

/-- Whitespace split with at most `m` cuts, from the left. -/
partial def splitWs (l : List Char) (m : Option Nat) (out : Array String := #[]) : List String :=
  let l := l.dropWhile isSpace
  if l.isEmpty then out.toList else
  match m with
  | some 0 => (out.push (String.ofList l)).toList
  | _ =>
    let (w, r) := l.span (!isSpace ·)
    splitWs r (m.map (· - 1)) (out.push (String.ofList w))

@[extern c inline "({ lean_object* s_ = #1; const char* c_ = lean_string_cstr(s_); size_t n_ = lean_string_size(s_) - 1; lean_object* r_ = lean_box(0); if (lean_string_len(s_) == n_) { lean_object* a_ = lean_mk_empty_array(); size_t i_ = 0; for (;;) { while (i_ < n_ && (c_[i_] == 32 || (c_[i_] >= 9 && c_[i_] <= 13) || (c_[i_] >= 28 && c_[i_] <= 31))) i_++; if (i_ >= n_) break; size_t b_ = i_; while (i_ < n_ && !(c_[i_] == 32 || (c_[i_] >= 9 && c_[i_] <= 13) || (c_[i_] >= 28 && c_[i_] <= 31))) i_++; lean_object* v_ = lean_alloc_ctor(7, 1, 0); lean_ctor_set(v_, 0, lean_mk_string_unchecked(c_ + b_, i_ - b_, i_ - b_)); a_ = lean_array_push(a_, v_); } r_ = lean_alloc_ctor(1, 1, 0); lean_ctor_set(r_, 0, a_); } r_; })"]
private opaque wordsPrim (s : @& String) : Option (Array Value)
/-- `s.split()` of an ASCII string. -/
@[noinline] def asciiWords (s : @& String) : Option (Array Value) := wordsPrim s

def splitSep (s sep : String) (m : Option Nat) (right : Bool) : List String :=
  let ps := s.splitOn sep
  match m with
  | none => ps
  | some m =>
    if ps.length ≤ m + 1 then ps
    else if right then let k := ps.length - m; sep.intercalate (ps.take k) :: ps.drop k
    else ps.take m ++ [sep.intercalate (ps.drop m)]

def isLineEnd (c : Char) : Bool := [10, 11, 12, 13, 0x1c, 0x1d, 0x1e, 0x85, 0x2028, 0x2029].contains c.toNat

partial def splitLines (l : List Char) (keep : Bool) (cur : List Char) : List String :=
  let emit (e : List Char) (r : List Char) := String.ofList ((if keep then e.reverse ++ cur else cur).reverse) :: splitLines r keep []
  match l with
  | [] => if cur.isEmpty then [] else [String.ofList cur.reverse]
  | '\r' :: '\n' :: r => emit ['\r', '\n'] r
  | c :: r => if isLineEnd c then emit [c] r else splitLines r keep (c :: cur)

def replaceS (s old new : String) (count : Int) : String :=
  if old.isEmpty then
    let l := s.toList
    let n := if count < 0 then l.length + 1 else count.toNat
    let (out, k) := l.foldl (fun (a, k) c => if k < n then ((a ++ new).push c, k + 1) else (a.push c, k)) ("", 0)
    if k < n then out ++ new else out
  else new.intercalate (splitSepN s old count)
where
  splitSepN (s old : String) (count : Int) : List String :=
    let ps := s.splitOn old
    if count < 0 || ps.length ≤ count.toNat + 1 then ps else ps.take count.toNat ++ [old.intercalate (ps.drop count.toNat)]

def padStr (s : String) (w : Nat) (fill : Char) (mode : Char) : String :=
  let n := w - s.length
  if n == 0 then s else
  match mode with
  | '<' => s ++ rep fill n
  | '>' => rep fill n ++ s
  | _ => let l := n / 2 + (n &&& w &&& 1); rep fill l ++ s ++ rep fill (n - l)

-- ============================================================
-- Encodings
-- ============================================================

def unLatin1 (s : String) : ByteArray := s.foldl (fun b c => b.push c.toNat.toUInt8) .empty
-- ============================================================
-- Formatting
-- ============================================================

def asciiText (s : String) : String :=
  foldP s (fun a n => if n < 127 then a.push (Char.ofNat n) else a ++ if n < 256 then "\\x" ++ hexPad n 2 else if n < 65536 then "\\u" ++ hexPad n 4 else "\\U" ++ hexPad n 8) ""
def asciiV (v : Value) : M String := do let s ← reprV v; textOk s 12; return asciiText s

/-- `a ++ b`, or the one that is not empty: a text made of one other text alone is that text, as with `_PyUnicodeWriter`. -/
@[inline] def addText (a b : String) : String := if b.isEmpty then a else if a.isEmpty then b else a ++ b
/-- The usual conversions of strings, small integers and floats; `none` when there is anything else. `b` holds the bytes of `fmt`. -/
partial def percentQuick (fmt : @& String) (b : @& ByteArray) (xs : @& Array Value) (i k st : Nat) (out : String) : Option String :=
  if i ≥ b.size then (if k == xs.size then some (if st == 0 then fmt else addText out (String.Pos.Raw.extract fmt ⟨st⟩ ⟨i⟩)) else none)
  else if b.get! i != 37 then percentQuick fmt b xs (i + 1) k st out
  else if i + 1 ≥ b.size then none
  else
    let c := b.get! (i + 1)
    let out := if st == i then out else addText out (String.Pos.Raw.extract fmt ⟨st⟩ ⟨i⟩)
    if c == 37 then percentQuick fmt b xs (i + 2) k (i + 2) (out.push '%')
    else if c < 97 then
      -- [-0][width][.precision]
      let i0 := i
      let i := i + 1
      let left := b.get! i == 45
      let zero := b.get! i == 48
      let i := if left || zero then i + 1 else i
      let rec num (i n : Nat) : Nat × Nat := if i < b.size && b.get! i ≥ 48 && b.get! i ≤ 57 && n < 10000 then num (i + 1) (n * 10 + ((b.get! i).toNat - 48)) else (i, n)
      let (i, width) := num i 0
      let dot := i < b.size && b.get! i == 46
      let (i, prec) := if dot then num (i + 1) 0 else (i, 6)
      if i ≥ b.size || i == i0 + 1 then none else
      let c := b.get! i
      let pad (neg : Bool) (t : String) : String :=
        let n := (if neg then 1 else 0) + t.length
        if width ≤ n && !neg then addText out t
        else if left then (if neg then out.push '-' else out) ++ (t.pushn ' ' (width - n))
        else if zero then ((if neg then out.push '-' else out).pushn '0' (width - n)) ++ t
        else (let o := out.pushn ' ' (width - n); if neg then o.push '-' else o) ++ t
      match xs[k]? with
      | some (.int n) => if (c == 100 || (c == 115 && !zero)) && !dot && n.natAbs < 1000000000000000000 then percentQuick fmt b xs (i + 1) (k + 1) (i + 1) (pad (n < 0) (toString n.natAbs)) else none
      | some (.str s) => if c == 115 && !dot && !zero then percentQuick fmt b xs (i + 1) (k + 1) (i + 1) (pad false s) else none
      | some (.float f) => if (c == 101 || c == 102 || c == 103) && prec ≤ 100 && f.isFinite then percentQuick fmt b xs (i + 1) (k + 1) (i + 1) (pad (isNegF f) (printf f.abs c prec.toUInt32)) else none
      | _ => none
    else match xs[k]? with
      | some (.float f) => if (c == 101 || c == 102 || c == 103) && f.isFinite then percentQuick fmt b xs (i + 2) (k + 1) (i + 2) ((if isNegF f then out.push '-' else out) ++ printf f.abs c 6) else none
      | some (.int n) => if (c == 100 || c == 115) && n.natAbs < 1000000000000000000 then percentQuick fmt b xs (i + 2) (k + 1) (i + 2) (out ++ toString n) else none
      | some (.str s) | some (.wide s) => if c == 115 then percentQuick fmt b xs (i + 2) (k + 1) (i + 2) (addText out s) else none
      | _ => none

/-- `fmt % args` on text; `bytes` formatting goes through Latin-1. -/
partial def percent (fmt : String) (args : Value) (bytesMode : Bool) : M String := do
  let size : Value → Nat | .str s | .wide s => s.utf8ByteSize | .bytes b => 2 * b.size | _ => 0
  let all := match args with | .tuple a => a.foldl (fun n v => n + size v) 0 | v => size v
  if all > 0x40000 then sizeOk (3 * (fmt.utf8ByteSize + all))
  if !bytesMode then
    let xs := match args with | .tuple a => a | .int _ | .str _ | .wide _ | .float _ => #[args] | _ => #[.none]
    if let some s := percentQuick fmt fmt.toUTF8 xs 0 0 0 "" then return s
  let f := (String.chars! fmt)
  let tup := match args.prim with | .tuple a => some a | _ => none
  let isMap ← match args.prim with
    | .tuple _ | .str _ | .wide _ => pure false
    | .bytes _ | .bytearray _ => pure !bytesMode
    | .cls _ => pure false
    | _ => do pure (← special args "__getitem__").isSome
  let mut args := args
  let mut len : Int := match tup with | some a => a.size | none => -1
  let mut idx : Int := match tup with | some _ => 0 | none => -2
  let mut out := ""
  let mut i := 0
  let stop {α : Type} : M α := valueError "incomplete format"
  let few {α : Type} : M α := typeError "not enough arguments for format string"
  let orig := args
  while i < f.size do
    if f[i]! != '%' then
      out := out.push f[i]!
      i := i + 1
      continue
    i := i + 1
    if i < f.size && f[i]! == '(' then
      if !isMap then typeError "format requires a mapping"
      let st := i + 1
      let mut depth := 1
      i := st
      while i < f.size && depth > 0 do
        if f[i]! == ')' then depth := depth - 1 else if f[i]! == '(' then depth := depth + 1
        i := i + 1
      if depth > 0 then valueError "incomplete format key"
      let k := String.ofList (f.extract st (i - 1)).toList
      args ← getitem orig (if bytesMode then .bytes (unLatin1 k) else mkText k)
      len := -1
      idx := -2
    let mut flags := ""
    while i < f.size && "-+ #0".contains f[i]! do
      flags := flags.push f[i]!
      i := i + 1
    let mut left := flags.contains '-'
    let mut width := 0
    let mut prec : Option Nat := none
    -- a number, or `*` for the next argument
    for part in [0, 1] do
      if part == 1 then
        if !(i < f.size && f[i]! == '.') then break
        i := i + 1
        prec := some 0
      if i < f.size && f[i]! == '*' then
        i := i + 1
        if !(idx < len) then few
        let v := if len < 0 then args else (tup.getD #[])[idx.toNat]!
        idx := idx + 1
        let n ← match v.prim with | .int n => pure n | .bool b => pure (if b then 1 else 0) | _ => typeError "* wants int"
        if part == 0 then
          if n.natAbs > 0x7FFFFFFFFFFFFFFF then raise "OverflowError" "Python int too large to convert to C ssize_t"
          if n < 0 then left := true
          width := n.natAbs
        else
          if n.natAbs > 0x7FFFFFFF then raise "OverflowError" "Python int too large to convert to C int"
          prec := some n.toNat
      else
        let mut n := 0
        while i < f.size && f[i]!.isDigit do
          n := n * 10 + (f[i]!.toNat - 48)
          if part == 0 && n > 0x7FFFFFFFFFFFFFFF then valueError "width too big"
          if part == 1 && n > 0x7FFFFFFF then valueError (if bytesMode then "prec too big" else "precision too big")
          i := i + 1
        if part == 0 then width := n else prec := some n
    if i < f.size && "hlL".contains f[i]! then i := i + 1
    if i ≥ f.size then stop
    let ty := f[i]!
    i := i + 1
    if ty == '%' && f[i - 2]! == '%' then
      out := out.push '%'
      continue
    if !(idx < len) then few
    let v := if len < 0 then args else (tup.getD #[])[idx.toNat]!
    idx := idx + 1
    sizeOk width 4
    let zero := flags.contains '0'
    let alt := flags.contains '#'
    let cut (s : String) := match prec with | some p => if p ≥ lenP s then s else if hasEsc s then ((units s).extract 0 p).foldl (· ++ ·) "" else charSlice s 0 p | none => s
    -- sign, prefix, body, whether zeros may fill
    let mut sign := ""
    let mut pre := ""
    let mut body := ""
    let mut num := false
    let minus (neg : Bool) := if neg then "-" else if flags.contains '+' then "+" else if flags.contains ' ' then " " else ""
    match ty with
    | 's' | 'b' =>
      if !bytesMode then
        if ty == 'b' then bad ty (i - 1)
        body := cut (← strV v)
      else
        let viaB ← if v.prim matches .bytes _ | .bytearray _ then pure none else special v "__bytes__"
        match viaB with
        | some g =>
          let r ← call g #[v]
          let some b ← bytesOf? r | typeError s!"__bytes__ returned non-bytes (type {← typeName r})"
          body := cut (latin1 b)
        | none => match ← bytesAny? v with
          | some b => body := cut (latin1 b)
          | none => typeError s!"%b requires a bytes-like object, or an object that implements __bytes__, not '{← typeName v}'"
    | 'r' => body := cut (← if bytesMode then asciiV v else reprV v)
    | 'a' => body := cut (← asciiV v)
    | 'c' =>
      if bytesMode then
        let one (b : ByteArray) : M String := do
          if b.size != 1 then typeError "%c requires an integer in range(256) or a single byte"
          return latin1 b
        body ← match v.prim with
          | .bytes b => one b
          | .bytearray r => do one (← (r.ref ByteArray).get)
          | _ => match ← index? v with
            | some n => if n < 0 || n > 255 then raise "OverflowError" "%c arg not in range(256)" else pure (Char.ofNat n.toNat).toString
            | none => typeError "%c requires an integer in range(256) or a single byte"
      else
        body ← match v.prim with
          | .str s | .wide s => if lenP s == 1 then pure s else typeError "%c requires int or char"
          | _ => match ← index? v with
            | some n => if n < 0 || n > 0x10FFFF then raise "OverflowError" "%c arg not in range(0x110000)" else pure (strN n.toNat)
            | none => typeError "%c requires int or char"
    | 'd' | 'i' | 'u' | 'x' | 'X' | 'o' =>
      let hex := ty == 'x' || ty == 'X' || ty == 'o'
      let wrong {α : Type} : M α := do typeError s!"%{if bytesMode && ty == 'i' then 'd' else ty} format: {if hex then "an integer" else "a real number"} is required, not {← typeName v}"
      -- a subclass of `float` is asked by its `__int__`
      let n ← match if v matches .obj _ _ (.float _) then .unbound else v.prim with
        | .int n => pure n
        | .bool b => pure (if b then 1 else 0)
        | .float x => if hex then wrong else floatToInt x
        | _ =>
          if hex then
            match ← index? v with | some n => pure n | none => wrong
          else if (← special v "__int__").isSome then
            match (← call ((← special v "__int__").getD .none) #[v]).prim with
            | .int n => pure n
            | r => typeError s!"__int__ returned non-int (type {← typeName r})"
          else match ← index? v with | some n => pure n | none => wrong
      let a := n.natAbs
      if a.log2 > 0x40000 then sizeOk a.log2 5
      body ← match ty with
        | 'x' => pure (natBase a 16) | 'X' => pure (natBase a 16).toUpper | 'o' => pure (natBase a 8)
        | _ => intText a
      if alt && hex then pre := if ty == 'o' then "0o" else if ty == 'x' then "0x" else "0X"
      if let some p := prec then
        if p > 0x7FFFFFFF - 3 then raise "OverflowError" "precision too large"
        if p > 0x40000 then sizeOk p 4
        body := rep '0' (p - body.length) ++ body
      sign := minus (n < 0)
      num := true
    | 'f' | 'F' | 'e' | 'E' | 'g' | 'G' =>
      let x ← if (toFloat? v).isNone && (← special v "__float__").isNone && (← special v "__index__").isNone then
          typeError ((if bytesMode then "float argument required" else "must be real number") ++ ", not " ++ (← typeName v))
        else toFloat v
      if prec.getD 0 > 0x7FFFFFFF - 1024 then valueError "precision too big"
      if let some p := prec then if p > 0x40000 then sizeOk p 8
      let t := fmtFloatBody x ty.toLower (prec.getD 6) alt
      body := if ty.isUpper then t.toUpper else t
      sign := minus (isNegF x && !x.isNaN)
      num := true
    | c => bad c (i - 1)
    let size := sign.length + pre.length + lenP body
    let pad := width - size
    if out.utf8ByteSize + body.utf8ByteSize > 0x40000 then textRoom out (body.utf8ByteSize + pad + 8)
    if pad == 0 then out := addText (addText (addText out sign) pre) body
    else if left then out := out ++ sign ++ pre ++ body ++ rep ' ' pad
    else if num && zero then out := out ++ sign ++ pre ++ rep '0' pad ++ body
    else out := out ++ rep ' ' pad ++ sign ++ pre ++ body
  if idx < len && !isMap then typeError s!"not all arguments converted during {if bytesMode then "bytes" else "string"} formatting"
  return if hasChar fmt '%' then out else fmt
where
  bad {α : Type} (c : Char) (i : Nat) : M α :=
    valueError s!"unsupported format character '{if 31 ≤ c.toNat && c.toNat ≤ 126 then c else '?'}' (0x{natBase c.toNat 16}) at index {lenP (String.ofList (((String.chars! fmt).extract 0 i).toList))}"
  floatToInt (f : Float) : M Int := do
    if f.isNaN then valueError "cannot convert float NaN to integer"
    if f.isInf then raise "OverflowError" "cannot convert float infinity to integer"
    let (neg, m, e) := floatParts f
    let n : Int := if e ≥ 0 then m <<< e.toNat else m >>> (-e).toNat
    return if neg then -n else n

/-- One step of a format string: literal text, then possibly a field with its conversion and specification. -/
structure FmtItem where
  lit : String
  field : Option (String × Option Char × String) := none
  /-- The specification contains fields itself. -/
  nested : Bool := false
deriving Inhabited

/-- A field name that is a number. -/
def fmtIndex (s : String) : M (Option Nat) := do
  if s.isEmpty then return none
  let mut n := 0
  for c in s.toList do
    let some d := (if c.isDigit then some (c.toNat - 48) else if c.toNat < 128 then none else Uni.decimal? c.toNat) | return none
    n := n * 10 + d
    if n > 9223372036854775807 then valueError "Too many decimal digits in format string"
  return some n

/-- The item at `i`, and where the next one starts. -/
def fmtNext (cs : Array Char) (i : Nat) : M (FmtItem × Nat) := do
  let mut i := i
  let str (a b : Nat) : String := (cs.extract a b).foldl String.push ""
  let start := i
  let c (i : Nat) : Char := cs[i]?.getD ' '
  while i < cs.size && c i != '{' && c i != '}' do i := i + 1
  if i ≥ cs.size then return ({ lit := str start i }, i)
  let last := i + 1 ≥ cs.size
  if c i == '}' && (last || c (i + 1) != '}') then valueError "Single '}' encountered in format string"
  if c i == '{' && last then valueError "Single '{' encountered in format string"
  if c i == c (i + 1) then return ({ lit := str start (i + 1) }, i + 2)
  let lit := str start i
  -- the name ends at `}`, `:` or `!`
  i := i + 1
  let name := i
  while i < cs.size && c i != '}' && c i != ':' && c i != '!' do
    if c i == '{' then valueError "unexpected '{' in field name"
    if c i == '[' then
      i := i + 1
      while i < cs.size && c i != ']' do i := i + 1
      if i ≥ cs.size then break
    i := i + 1
  if i ≥ cs.size then valueError "expected '}' before end of string"
  let name := str name i
  if c i == '}' then return ({ lit, field := some (name, none, "") }, i + 1)
  let mut conv := none
  if c i == '!' then
    if i + 1 ≥ cs.size then valueError "end of string while looking for conversion specifier"
    conv := some (c (i + 1))
    i := i + 2
    if i < cs.size then
      if c i == '}' then return ({ lit, field := some (name, conv, "") }, i + 1)
      if c i != ':' then valueError "expected ':' after conversion specifier"
  i := i + 1
  let spec := i
  let mut depth := 1
  let mut nested := false
  while i < cs.size do
    if c i == '{' then
      depth := depth + 1
      nested := true
    else if c i == '}' then
      depth := depth - 1
      if depth == 0 then return ({ lit, field := some (name, conv, str spec i), nested }, i + 1)
    i := i + 1
  valueError "unmatched '{' in format spec"

/-- First part of a field name, and the attributes (`true`) and items after it. -/
def fmtSplit (s : String) : M (Value × Array (Bool × Value) × Option Value) := do
  let val (s : String) : M Value := return match ← fmtIndex s with | some n => .int n | none => mkText s
  if !(hasChar s '.' || hasChar s '[') then return (← val s, #[], none)
  let cs := (String.chars! s)
  let stop (c : Char) : Bool := c == '.' || c == '['
  let str (a b : Nat) : String := (cs.extract a b).foldl String.push ""
  let mut i := 0
  while Nat.blt i cs.size && !stop cs[i]! do i := i + 1
  let first ← val (str 0 i)
  -- an error is only seen once the parts before it are used
  let r ← mkCell #[]
  let rest : M Unit := do
   let mut i := i
   while Nat.blt i cs.size do
    let start := i + 1
    let c := cs[i]!
    i := start
    if c == '.' then
      while Nat.blt i cs.size && !stop cs[i]! do i := i + 1
      if i == start then valueError "Empty attribute in format string"
      r.modify (·.push (true, mkText (str start i)))
    else if c == '[' then
      while Nat.blt i cs.size && cs[i]! != ']' do i := i + 1
      if i ≥ cs.size then valueError "Missing ']' in format string"
      if i == start then valueError "Empty attribute in format string"
      let k ← val (str start i)
      r.modify (·.push (false, k))
      i := i + 1
    else valueError "Only '.' or '[' may follow ']' in format field specifier"
  let e ← try rest; pure none catch e => pure (some e)
  return (first, ← r.get, e)

/-- What `v.format()` and `v % x` give for the text `s` of `v`: without anything to replace, CPython gives back the object, even of a subclass. -/
def asGiven (v : Value) (s r : String) (percent := false) : Value :=
  if v matches .obj .. then (if s.isEmpty || s.any (fun c => if percent then c == '%' else c == '{' || c == '}') then mkText r else v) else mkText r

/-- `str.format`; without `args`, `str.format_map`. -/
partial def strFormat (fmt : String) (args : Option (Array Value)) (get : String → M Value) : M String := do
  go (← mkCell (some 0)) 2 fmt
where
  field (auto : Cell (Option Nat)) (name : String) : M Value := do
    let (first, rest, bad) ← if name.isEmpty then pure (.lit "", #[], none) else fmtSplit name
    let mut v ← match first with
      | .str "" => do
        match ← auto.get with
        | none => valueError "cannot switch from manual field specification to automatic field numbering"
        | some i => auto.set (some (i + 1)); at_ i
      | .int i => do
        if (← auto.get).any (· > 0) then valueError "cannot switch from automatic field numbering to manual field specification"
        auto.set none
        at_ i.toNat
      | .str n | .wide n => get n
      | v => pure v
    for (attr, k) in rest do
      v ← match attr, k with
        | true, .str n | true, .wide n => getattr v n
        | _, k => getitem v k
    if let some e := bad then throw e
    return v
  at_ (i : Nat) : M Value := do
    let some args := args | valueError "Format string contains positional fields"
    match args[i]? with
    | some v => return v
    | none => indexError s!"Replacement index {i} out of range for positional args tuple"
  go (auto : Cell (Option Nat)) (depth : Nat) (s : String) : M String := do
    if depth == 0 then valueError "Max string recursion exceeded"
    if !(hasChar s '{' || hasChar s '}') then return s
    if s.utf8ByteSize > 0x40000 then sizeOk s.length 32
    let cs := (String.chars! s)
    let mut i := 0
    let mut acc := ""
    while Nat.blt i cs.size do
      let (it, j) ← fmtNext cs i
      i := j
      acc := addText acc it.lit
      let some (name, conv, spec) := it.field | continue
      let v ← field auto name
      let v ← match conv with
        | none => pure v
        | some 'r' => pure (mkText (← reprV v))
        | some 's' => strObj v
        | some 'a' => pure (mkText (← asciiV v))
        | some c => valueError s!"Unknown conversion specifier {if c.toNat > 32 && c.toNat < 127 then c.toString else "\\x" ++ String.ofList (Nat.toDigits 16 c.toNat)}"
      let spec ← if it.nested then go auto (depth - 1) spec else pure spec
      let t ← formatV v spec
      if acc.utf8ByteSize + t.utf8ByteSize > 0x40000 then textRoom acc t.utf8ByteSize
      acc := addText acc t
    return acc

-- ============================================================
-- str methods
-- ============================================================

def strs (l : List String) : BaseIO Value := mkList (l.map mkText).toArray
def selfS (a : Array Value) : M String := strArg a[0]! "self"
def optNat (v : Value) : M (Option Nat) := do
  match v with
  | .none | .unbound => return none
  | v => let n ← index v; return if n < 0 then none else some n.toNat

def initStr : BaseIO Unit := do
  let conv (n : String) (f : String → String) := regN strT n 0 0 fun a => do
    let s ← selfS a
    -- text that is not ASCII grows character by character, some of these from an array of characters
    if s.utf8ByteSize > 0x40000 then sizeOk s.utf8ByteSize (if (n == "upper" || n == "lower") && isAsciiS s then 1 else 40)
    return mkText (f s)
  conv "upper" upperS
  conv "lower" lowerS
  conv "casefold" fun s => s.foldl (fun a c => if c.toNat < 128 then a.push c.toLower else a ++ Uni.mapCase Uni.tFold.get c) ""
  conv "title" titleS
  conv "capitalize" fun s => match s.toList with | [] => "" | c :: _ => let cs := (String.chars! s); titleC c ++ ((List.range (cs.size - 1)).foldl (fun a i => a ++ lowerAt cs (i + 1)) "")
  conv "swapcase" fun s => let cs := (String.chars! s); (List.range cs.size).foldl (fun a i => let c := cs[i]!; if isUpperC c then a ++ lowerAt cs i else if isLowerC c then a ++ upperC c else a.push c) ""
  let test (n : String) (p : Char → Bool) := regN strT n 0 0 fun a => do let s ← selfS a; return .bool (!s.isEmpty && s.all p)
  let isDig (c : Char) : Bool := c.isDigit || (c.toNat ≥ 128 && Uni.decimalP c.toNat)
  let isDigit' (c : Char) : Bool := c.isDigit || (c.toNat ≥ 128 && Uni.digitP c.toNat)
  let isNum (c : Char) : Bool := c.isDigit || (c.toNat ≥ 128 && Uni.numericP c.toNat)
  test "isalpha" isAlphaC
  test "isdecimal" isDig
  test "isdigit" isDigit'
  test "isnumeric" isNum
  test "isalnum" fun c => isAlphaC c || isDig c || isDigit' c || isNum c
  test "isspace" isSpace
  regN strT "isascii" 0 0 fun a => return .bool (isAsciiS (← selfS a))
  regN strT "isprintable" 0 0 fun a => return .bool ((← selfS a).all isPrintable)
  regN strT "isidentifier" 0 0 fun a => do let s ← selfS a; textOk s 1; return .bool (isIdentS s)
  regN strT "islower" 0 0 fun a => do let s ← selfS a; return .bool (s.any isLowerC && !s.any fun c => isUpperC c || isTitleC c)
  regN strT "isupper" 0 0 fun a => do let s ← selfS a; return .bool (s.any isUpperC && !s.any fun c => isLowerC c || isTitleC c)
  regN strT "istitle" 0 0 fun a => do
    let s ← selfS a
    let (ok, some_, _) := s.foldl (fun (ok, any, prev) c =>
      if isUpperC c || isTitleC c then (ok && !prev, true, true) else if isLowerC c then (ok && prev, true, true) else (ok, any, false)) (true, false, false)
    return .bool (ok && some_)
  for (n, right) in [("find", false), ("rfind", true), ("index", false), ("rindex", true)] do
    regN strT n 1 3 fun a => do
      let s ← selfS a
      let p ← strArg a[1]! s!"{n}() argument 1"
      let (lo, hi) ← span a 2 s.length
      match ← strFind s p lo hi right with
      | some i => return .int i
      | none => if n == "find" || n == "rfind" then return .int (-1) else valueError "substring not found"
  regN strT "count" 1 3 fun a => do
    let s ← selfS a
    let p ← strArg a[1]! "count() argument 1"
    let (lo, hi) ← span a 2 s.length
    if p.isEmpty then return .int (if lo ≤ hi then hi - lo + 1 else 0)
    return .int (← countIn s p lo hi).1
  for (n, pre) in [("startswith", true), ("endswith", false)] do
    regN strT n 1 3 fun a => do
      let s ← selfS a
      let (lo, hi) ← span a 2 s.length
      let from_ ← spanFrom s lo hi
      let to_ ← spanTo s lo hi from_
      let test (p : Value) : M Bool := do
        match p.prim with
        | .str p | .wide p => return if pre then textBegins s p from_.1 to_.1 else textEnds s p from_.1 to_.1
        | _ => typeError s!"{n} first arg must be str or a tuple of str, not {← typeName p}"
      match a[1]! with
      | .tuple ps => return .bool (← ps.anyM test)
      | p => return .bool (← test p)
  for (n, right) in [("split", false), ("rsplit", true)] do
    regN strT n 0 2 (names := ["sep", "maxsplit"]) fun a => do
      let s ← selfS a
      let m ← optNat (opt a 2)
      match opt a 1 with
      | .none =>
        if right && m.isSome then
          strs ((splitWs s.toList.reverse m).reverse.map fun w => String.ofList w.toList.reverse)
        else strs (splitWs s.toList m)
      | sep => do
        let sep ← strArg sep "sep"
        if sep.isEmpty then valueError "empty separator"
        strs (splitSep s sep m right)
  regN strT "splitlines" 0 1 (names := ["keepends"]) fun a => do strs (splitLines (← selfS a).toList (← truthy (opt a 1)) [])
  for (n, right) in [("partition", false), ("rpartition", true)] do
    regN strT n 1 1 fun a => do
      let s ← selfS a
      let p ← strArg a[1]! "sep"
      if p.isEmpty then valueError "empty separator"
      match splitSep s p (some 1) right with
      | [x, y] => return .tuple #[mkText x, mkText p, mkText y]
      | _ => return .tuple (if right then #[.lit "", .lit "", mkText s] else #[mkText s, .lit "", .lit ""])
  for (n, l, rr) in [("strip", true, true), ("lstrip", true, false), ("rstrip", false, true)] do
    regN strT n 0 1 fun a => do
      let s ← selfS a
      let p : Char → Bool ← match opt a 1 with
        | .none => pure isSpace
        | c => do let cs := (← strArg c s!"{n} arg").toList; pure fun c => cs.contains c
      let s := if l then (s.dropWhile p).toString else s
      return mkText (if rr then (s.dropEndWhile p).toString else s)
  regN strT "replace" 2 3 (names := ["", "", "count"]) fun a => do
    return mkText (replaceS (← selfS a) (← strArg a[1]! "replace() argument 1") (← strArg a[2]! "replace() argument 2") (← index (opt a 3 (.int (-1)))))
  regN strT "join" 1 1 fun a => do
    let s ← selfS a
    let xs ← toArr a[1]!
    let mut out := ""
    for h : i in [0:xs.size] do
      if i > 0 then out := out ++ s
      match xs[i].prim with
      | .str t | .wide t => out := out ++ t
      | v => typeError s!"sequence item {i}: expected str instance, {← typeName v} found"
    return mkText out
  for (n, m) in [("ljust", '<'), ("rjust", '>'), ("center", '^')] do
    regN strT n 1 2 fun a => do
      let f ← strArg (opt a 2 (.lit " ")) "fill character"
      if f.length != 1 then typeError "The fill character must be exactly one character long"
      let w := (← index a[1]!).toNat
      sizeOk w
      return mkText (padStr (← selfS a) w f.toList.head! m)
  regN strT "zfill" 1 1 fun a => do
    let s ← selfS a
    let n := (← index a[1]!).toNat - s.length
    sizeOk n
    return mkText (if s.startsWith "-" || s.startsWith "+" then (s.take 1).toString ++ rep '0' n ++ (s.drop 1).toString else rep '0' n ++ s)
  regN strT "removeprefix" 1 1 fun a => do
    let s ← selfS a
    let p ← strArg a[1]! "removeprefix() argument"
    return mkText (if p.isPrefixOf s then (s.drop p.length).toString else s)
  regN strT "removesuffix" 1 1 fun a => do
    let s ← selfS a
    let p ← strArg a[1]! "removesuffix() argument"
    return mkText (if s.endsWith p then (s.dropEnd p.length).toString else s)
  regN strT "expandtabs" 0 1 (names := ["tabsize"]) fun a => do
    let n := (← index (opt a 1 (.int 8))).toNat
    if n > 0x1000000000 && (← selfS a).contains '\t' then raise "OverflowError" "new string is too long"
    return mkText ((← selfS a).foldl (fun (s, c) ch =>
      if ch == '\t' then let k := if n == 0 then 0 else n - c % n; (s ++ rep ' ' k, c + k)
      else (s.push ch, if ch == '\n' || ch == '\r' then 0 else c + 1)) ("", 0)).1
  regN strT "encode" 0 2 (names := ["encoding", "errors"]) fun a => do
    return .bytes (← encodeS (← selfS a) (← strArg (opt a 1 (.lit "utf-8")) "encoding") (← strArg (opt a 2 (.lit "strict")) "errors"))
  regN strT "translate" 1 1 fun a => do
    let mut out := ""
    for c in (← selfS a).toList do
      let v ← try getitem a[1]! (.int c.toNat) catch e => if ← isExc e "LookupError" then pure (mkText c.toString) else throw e
      match v with
      | .none => pure ()
      | .int n => out := out.push (Char.ofNat n.toNat)
      | v => out := out ++ (← strArg v "character mapping")
    return mkText out
  regStatic strT "maketrans" fun a _ => do
    let mut d := Dict.empty
    match a with
    | #[m] =>
      let items ← match m with
        | .dict r => (·.items) <$> rdDict r
        | _ => typeError "if you give only one argument to maketrans it must be a dict"
      for (k, v) in items do
        let k := match k with | .str s | .wide s => Value.int s.toList.head!.toNat | k => k
        d ← dictSet d k v
    | _ =>
      let x ← strArg a[0]! "maketrans() argument"
      let y ← strArg a[1]! "maketrans() argument"
      if x.length != y.length then valueError "the first two maketrans arguments must have equal length"
      for (p, q) in x.toList.zip y.toList do d ← dictSet d (.int p.toNat) (.int q.toNat)
      for c in (← strArg (opt a 2 (.lit "")) "maketrans() argument").toList do d ← dictSet d (.int c.toNat) .none
    mkDict d
  reg strT "format" fun a kw => do
    let own ← if ← anyOwn.get then some <$> dictOfKw kw else pure none
    let s ← selfS (a.map Value.prim)
    let r ← strFormat s (some (a.extract 1 a.size)) fun n => do match ← (match own with | some d => d.ask n | none => return kw.find n : M (Option Value)) with
      | some v => return v
      | none => keyError (mkText n)
    return asGiven a[0]! s r
  regN strT "format_map" 1 1 fun a => do
    let s ← selfS a
    return asGiven a[0]! s (← strFormat s none fun n => getitem a[1]! (mkText n))

-- ============================================================
-- bytes / bytearray methods
-- ============================================================

partial def fromLatin (ba : Bool) (v : Value) : M Value := do
  match v with
  | .str s | .wide s => if ba then return .bytearray (← mkU (unLatin1 s)) else return .bytes (unLatin1 s)
  | .tuple a => return .tuple (← a.mapM (fromLatin ba))
  | .list r => mkList (← (← rdList r).mapM (fromLatin ba))
  | v => return v

partial def toLatin (v : Value) : M Value := do
  match v with
  | .tuple a => return .tuple (← a.mapM toLatin)
  | .str _ | .wide _ => typeError "a bytes-like object is required, not 'str'"
  | v => match ← bytesOf? v with
    | some b => return mkText (latin1 b)
    | none => return v

def unhex (s : String) : M ByteArray := do
  textOk s 2
  if let some b := unhex? s.toUTF8 then return b
  let l := (String.chars! s)
  let bad {α : Type} (i : Nat) : M α := valueError s!"non-hexadecimal number found in fromhex() arg at position {i}"
  if let some i := l.findIdx? (·.toNat > 127) then bad i
  let digit (i : Nat) : M Nat := do
    match l[i]?.bind digitVal with
    | some d => if d < 16 then return d else bad i
    | none => bad i
  let mut out := ByteArray.empty
  let mut i := 0
  while Nat.blt i l.size do
    if l[i]! == ' ' || (l[i]!.toNat ≥ 9 && l[i]!.toNat ≤ 13) then i := i + 1
    else
      let x ← digit i
      let y ← digit (i + 1)
      out := out.push (x * 16 + y).toUInt8
      i := i + 2
  return out

def selfB (a : Array Value) : M ByteArray := do
  match ← bytesOf? a[0]! with
  | some b => return b
  | none => typeError s!"a bytes-like object is required, not '{← typeName a[0]!}'"

def initBytes : BaseIO Unit := do
  let .cls st := strT | return
  let sns ← rdDict (← rdCls st).ns
  for (c, ba) in [(bytesT, false), (bytearrayT, true)] do
    -- share the text implementation through Latin-1
    for n in ["upper", "lower", "title", "capitalize", "swapcase", "isalpha", "isdigit", "isalnum", "isspace", "islower", "isupper",
        "istitle", "isascii", "find", "rfind", "index", "rindex", "count", "startswith", "endswith", "split", "rsplit", "splitlines", "partition",
        "rpartition", "strip", "lstrip", "rstrip", "replace", "ljust", "rjust", "center", "zfill", "removeprefix",
        "removesuffix", "expandtabs"] do
      if let some f := sns.getStr? n then
        let intArg := ["find", "rfind", "index", "rindex", "count"].contains n
        reg c n fun a kw => do
          let mut xs := #[mkText (latin1 (← selfB a))]
          for h : i in [1:a.size] do
            let x ← match a[i], i == 1 && intArg with
              | .int x, true => pure (mkText (Char.ofNat x.toNat).toString)
              | v, _ => toLatin v
            xs := xs.push x
          fromLatin ba (← callKw f xs (← kw.mapM fun (k, v) => return (k, ← toLatin v)))
    let wrap (b : ByteArray) : M Value := do if ba then return .bytearray (← mkU b) else return .bytes b
    regN c "join" 1 1 fun a => do
      let s ← selfB a
      let xs ← toArr a[1]!
      let mut out := ByteArray.empty
      for h : i in [0:xs.size] do
        if i > 0 && s.size > 0 then out := out ++ s
        match ← bytesPlain? xs[i] with
        | some b => out := out ++ b
        | none => typeError s!"sequence item {i}: expected a bytes-like object, {← typeName xs[i]} found"
      wrap out
    regN c "decode" 0 2 (names := ["encoding", "errors"]) fun a => do
      return mkText (← decodeB (← selfB a) (← strArg (opt a 1 (.lit "utf-8")) "encoding") (← strArg (opt a 2 (.lit "strict")) "errors"))
    regClass c "fromhex" fun a _ => do
      let b ← wrap (← unhex (← strArg a[1]! "fromhex() argument"))
      if isCls a[0]! c then return b else call a[0]! #[b]
    regN c "translate" 1 2 (names := ["", "delete"]) fun a => do
      let need (v : Value) : M ByteArray := do match ← bytesOf? v with | some b => pure b | none => typeError s!"a bytes-like object is required, not '{← typeName v}'"
      let t ← if a[1]! matches .none then pure none else some <$> need a[1]!
      let del ← match opt a 2 .unbound with | .unbound => pure ByteArray.empty | d => need d
      if let some t := t then if t.size != 256 then valueError "translation table must be 256 characters long"
      wrap ⟨((← selfB a).data.filter fun x => !del.data.contains x).map fun x => match t with | some t => t.get! x.toNat | none => x⟩
    regStatic c "maketrans" fun a _ => do
      let x := (← bytesOf? a[0]!).getD .empty
      let y := (← bytesOf? a[1]!).getD .empty
      let t : Array UInt8 := (Array.range 256).map (·.toUInt8)
      return .bytes ⟨(x.data.zip y.data).foldl (fun t (p, q) => t.set! p.toNat q) t⟩
  -- mutation
  let ref (v : Value) : Cell ByteArray := match v with | .bytearray r => r.ref ByteArray | _ => builtinsD.ref ByteArray
  let regN (c : Value) (name : String) (lo hi : Nat) (f : Array Value → M Value) : BaseIO Unit := regN c name lo hi fun a => do
    if name != "copy" && name != "reverse" then if let .bytearray r := a[0]! then noExports r
    f a
  regN bytearrayT "append" 1 1 fun a => do let b ← byteOf a[1]!; (ref a[0]!).modify (·.push b); return .none
  regN bytearrayT "extend" 1 1 fun a => do
    let xs := (← bytesOf? a[1]!).getD ⟨← (← toArr a[1]!).mapM byteOf⟩
    (ref a[0]!).modify (· ++ xs)
    return .none
  regN bytearrayT "clear" 0 0 fun a => do (ref a[0]!).set .empty; return .none
  regN bytearrayT "copy" 0 0 fun a => return .bytearray (← mkU (← selfB a))
  regN bytearrayT "reverse" 0 0 fun a => do (ref a[0]!).modify fun b => pickBytes b (b.size - 1) (-1) b.size; return .none
  regN bytearrayT "pop" 0 1 fun a => do
    let b ← selfB a
    if b.size == 0 then indexError "pop from empty bytearray"
    let i ← normIdx (← index (opt a 1 (.int (-1)))) b.size "pop"
    (ref a[0]!).set (b.extract 0 i ++ b.extract (i + 1) b.size)
    return .int (b.get! i).toNat
  regN bytearrayT "insert" 2 2 fun a => do
    let b ← selfB a
    let (i, _) ← span #[a[1]!] 0 b.size
    (ref a[0]!).set ((b.extract 0 i).push (← byteOf a[2]!) ++ b.extract i b.size)
    return .none
  regN bytearrayT "remove" 1 1 fun a => do
    let b ← selfB a
    let x ← byteOf a[1]!
    match b.data.findIdx? (· == x) with
    | some i => (ref a[0]!).set (b.extract 0 i ++ b.extract (i + 1) b.size); return .none
    | none => valueError "value not found in bytearray"

end LeanPython.VM
