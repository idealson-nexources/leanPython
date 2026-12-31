-- Searches in text that are done byte by byte in C, for the paths that go through whole files
import LeanPython.VM.Ref
import LeanPython.VM.Pieces
import LeanPython.VM.Points
set_option autoImplicit false

namespace LeanPython.VM

@[extern c inline "(uint8_t)(__builtin_memchr(lean_string_cstr(#1), (int)#2, lean_string_size(#1) - 1) != 0)"]
private opaque hasBytePrim (s : @& String) (c : UInt8) : { r : Bool // r = Ref.hasByte s c } := ⟨Ref.hasByte s c, rfl⟩
/-- Is the byte `c` in the UTF-8 of `s`? -/
@[noinline] def hasByteS (s : @& String) (c : UInt8) : Bool := (hasBytePrim s c).1
theorem hasByteS_eq (s : String) (c : UInt8) : hasByteS s c = Ref.hasByte s c := (hasBytePrim s c).2
/-- Is the character `c` in `s`? -/
def hasChar (s : String) (c : Char) : Bool := if c.val < 128 then hasByteS s c.val.toUInt8 else s.contains c
theorem hasChar_eq (s : String) (c : Char) : hasChar s c = s.contains c := by
  unfold hasChar
  split
  · rename_i h
    have h : c.val.toNat < 128 := h
    have e : c.val.toUInt8.toNat = c.val.toNat := by simp only [UInt32.toNat_toUInt8]; omega
    rw [hasByteS_eq, Ref.hasByte, String.contains_char_eq, Bool.eq_iff_iff]
    simp only [Ref.hasByte_ascii _ _ (by omega : c.val.toUInt8.toNat < 128), e, List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun ⟨x, m, k⟩ => Char.toNat_inj.mp k ▸ m, fun m => ⟨c, m, rfl⟩⟩
  · rfl

/-- False when no character of `s` is above U+FFFFF. -/
@[inline] def mayHaveSurr (s : String) : Bool := s.utf8ByteSize != s.length && hasByteS s 0xF4
/-- It may be true for nothing, never false for nothing. -/
theorem mayHaveSurr_of {s : String} {c : Char} (m : c ∈ s.toList) (h : 0x100000 ≤ c.toNat) : mayHaveSurr s = true := by
  rw [mayHaveSurr, hasByteS_eq, Bool.and_eq_true]
  refine ⟨?_, List.any_eq_true.mpr ⟨c, m, Ref.hasByte_f4 h⟩⟩
  rw [bne_iff_ne, Ref.size_eq]
  intro e
  have k : ∀ l : List Char, l.length ≤ (l.map Char.utf8Size).sum ∧ (c ∈ l → l.length < (l.map Char.utf8Size).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons d l ih =>
      have p := Char.utf8Size_pos d
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.mem_cons]
      refine ⟨by omega, fun q => ?_⟩
      rcases q with q | q
      · subst q
        have : 1 < c.utf8Size := by
          have := Char.utf8Size_eq_one_iff (c := c)
          have g : ¬ c.val ≤ 127 := by
            intro l; have l : c.val.toNat ≤ 127 := l; have h : 0x100000 ≤ c.val.toNat := h; omega
          have : c.utf8Size ≠ 1 := fun e => g (this.mp e)
          omega
        omega
      · have := ih.2 q; omega
  have := (k s.toList).2 m
  rw [String.length_toList] at this; omega
/-- So it may be asked before a search for such characters, without a change of its answer. -/
theorem mayHaveSurr_and (s : String) (p : Char → Bool) (h : ∀ c, p c = true → 0x100000 ≤ c.toNat) : (mayHaveSurr s && s.any p) = s.any p := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true]
  refine ⟨(·.2), fun a => ⟨?_, a⟩⟩
  rw [any_list, List.any_eq_true] at a
  exact let ⟨_, m, k⟩ := a; mayHaveSurr_of m (h _ k)
@[noinline] def anyReserved (s : String) : Bool := s.any isReserved
@[noinline] def anyEsc (s : String) : Bool := s.any (· == escC)
/-- Does the text hold a lone surrogate, or a character that is written as two (`Points.lean`)? The UTF-8 of both begins with F4. -/
@[inline] def hasSurr (s : String) : Bool := mayHaveSurr s && anyReserved s
theorem hasSurr_eq (s : String) : hasSurr s = s.any isReserved :=
  mayHaveSurr_and s _ fun c h => by
    rw [isReserved, Bool.and_eq_true] at h; have h : 0x10F000 ≤ c.toNat := of_decide_eq_true h.1; omega
/-- Is a character of the text written as two? -/
@[inline] def hasEsc (s : String) : Bool := mayHaveSurr s && anyEsc s
theorem hasEsc_eq (s : String) : hasEsc s = s.any (· == escC) :=
  mayHaveSurr_and s _ fun c h => by rw [beq_iff_eq] at h; subst h; decide
/-- How many code points it has. -/
def lenP (s : String) : Nat := if hasEsc s then (points s).size else s.length
theorem lenP_eq (s : String) : lenP s = (points s).size := by
  unfold lenP
  split
  · rfl
  · rename_i h; rw [hasEsc_eq, Bool.not_eq_true] at h; simp [points_plain s h, ← String.length_toList]
/-- `(points s).foldl f a`, without the array of the code points for a text that has no mark; `g` does with a character what `f` does with its code point. -/
@[inline] def foldPC {α : Type} (s : String) (f : α → Nat → α) (g : α → Char → α) (_ : ∀ a c, c ≠ escC → g a c = f a (ordC c)) (a : α) : α :=
  if hasEsc s then (points s).foldl f a else s.foldl g a
theorem foldPC_eq {α : Type} (s : String) (f : α → Nat → α) (g : α → Char → α) (h : ∀ a c, c ≠ escC → g a c = f a (ordC c)) (a : α) : foldPC s f g h a = (points s).foldl f a := by
  unfold foldPC
  split
  · rfl
  · rename_i e
    rw [hasEsc_eq, Bool.not_eq_true] at e
    rw [points_plain s e, String.foldl_eq_foldl_toList]
    rw [any_list, List.any_eq_false] at e
    simp only [List.foldl_toArray', List.foldl_map]
    generalize s.toList = l at e
    induction l generalizing a with
    | nil => rfl
    | cons c l ih =>
      have n : c ≠ escC := by simpa using e c List.mem_cons_self
      rw [List.foldl_cons, List.foldl_cons, h a c n, ih _ fun d m => e d (List.mem_cons_of_mem _ m)]
@[inline] def foldP {α : Type} (s : String) (f : α → Nat → α) (a : α) : α := foldPC s f (fun a c => f a (ordC c)) (fun _ _ _ => rfl) a
theorem foldP_eq {α : Type} (s : String) (f : α → Nat → α) (a : α) : foldP s f a = (points s).foldl f a := foldPC_eq ..
/-- A text whose characters stand for themselves, as a `String` made from bytes is, in our spelling. -/
def ofRaw (s : String) : String := if hasSurr s then spellRaw s else s
theorem ofRaw_eq (s : String) : ofRaw s = spellRaw s := by
  unfold ofRaw
  split
  · rfl
  · rename_i h; rw [hasSurr_eq, Bool.not_eq_true] at h; exact (spellRaw_plain s h).symm
/-- The way back, for a text without surrogates: source code is read as it stands. -/
def rawOf (s : String) : String := if hasEsc s then (points s).foldl (fun o n => o.push (Char.ofNat n)) "" else s
/-- The byte where the code point `k` after byte `i` begins, or the end. -/
def forthP (s : String) (i k : Nat) : Nat :=
  if h : k == 0 || i ≥ s.utf8ByteSize then min i s.utf8ByteSize else
  let c := String.Pos.Raw.get s ⟨i⟩
  let j := (String.Pos.Raw.next s ⟨i⟩).byteIdx
  forthP s (if c.toNat == escN then (String.Pos.Raw.next s ⟨j⟩).byteIdx else j) (k - 1)
termination_by s.utf8ByteSize - i
decreasing_by
  have n : ∀ a : Nat, a < (String.Pos.Raw.next s ⟨a⟩).byteIdx := fun a => by
    simp only [String.Pos.Raw.next, String.Pos.Raw.byteIdx_add_char]; exact Nat.lt_add_of_pos_right (Char.utf8Size_pos _)
  have a := n i
  have b := n (String.Pos.Raw.next s ⟨i⟩).byteIdx
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
  split <;> omega
/-- `a < b` as Python compares texts, by code points. -/
def ltP (a b : String) : Bool := if hasSurr a || hasSurr b then (points a).toList < (points b).toList else a < b
theorem ltP_eq (a b : String) : ltP a b = decide ((points a).toList < (points b).toList) := by
  unfold ltP
  split
  · rfl
  · rename_i h
    simp only [Bool.or_eq_true, not_or, hasSurr_eq, Bool.not_eq_true] at h
    rw [points_raw a h.1, points_raw b h.2, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    exact String.toList_lt_toList_iff.symm.trans (lt_map _ _)

-- a new text if all is ASCII, else an empty one
@[extern c inline "({ const char* p_ = (const char*)lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1), i_ = 0; uint64_t w_ = 0; \
  for (; i_ + 8 <= n_; i_ += 8) { uint64_t x_; __builtin_memcpy(&x_, p_ + i_, 8); w_ |= x_; } for (; i_ < n_; i_++) w_ |= (uint64_t)(unsigned char)p_[i_]; \
  (w_ & 0x8080808080808080ull) ? lean_mk_string_unchecked(\"\", 0, 0) : lean_mk_string_unchecked(p_, n_, n_); })"]
private opaque asciiPrim (b : @& ByteArray) : String
@[noinline] private def asciiText (b : @& ByteArray) : String := asciiPrim b
/-- `String.fromUTF8?`, faster for ASCII. -/
def utf8? (b : ByteArray) : Option String :=
  let s := asciiText b
  if s.utf8ByteSize == b.size then some s else String.fromUTF8? b

@[extern c inline "lean_mk_string_unchecked((const char*)lean_sarray_cptr(#1), lean_sarray_size(#1), lean_sarray_size(#1))"]
private opaque rawKeyPrim (b : @& ByteArray) : String
/-- Bytes as a key of a table of strings; it may not be a valid text, and is only to be compared and hashed. -/
@[noinline] def rawKey (b : @& ByteArray) : String := rawKeyPrim b

@[extern c inline "({ size_t n_ = lean_sarray_size(#1), z_ = n_ * #2; const uint8_t* p_ = lean_sarray_cptr(#1); lean_object* r_ = lean_alloc_sarray(1, z_, z_); uint8_t* o_ = lean_sarray_cptr(r_); \
  if (n_ == 1) __builtin_memset(o_, p_[0], z_); else if (z_) { size_t d_ = n_; __builtin_memcpy(o_, p_, n_); \
  while (d_ < z_) { size_t k_ = d_ < z_ - d_ ? d_ : z_ - d_; __builtin_memcpy(o_ + d_, o_, k_); d_ += k_; } } r_; })"]
private opaque repPrim (b : @& ByteArray) (n : USize) : ByteArray
@[noinline] private def repU (b : @& ByteArray) (n : USize) : ByteArray := repPrim b n
/-- `b`, `n` times; a new array even if it is empty, as in CPython. -/
def repBytes (b : ByteArray) (n : Int) : ByteArray := repU b n.toNat.toUSize
-- In one piece of the size of the result: to put the texts one after the other takes a block of twice the size next to one of the size, and keeps half of it empty: Lean has no `String` made with
-- a given room.
-- A result larger than what a machine can address ends the program, as any block that is refused: `sizeOk` comes first.
@[extern c inline "({ size_t n_ = lean_string_size(#1) - 1, k_ = #2, z_; if (__builtin_mul_overflow(n_, k_, &z_) || z_ > (size_t)-1 >> 1) lean_internal_panic_out_of_memory(); \
  lean_object* r_ = lean_alloc_object(sizeof(lean_string_object) + z_ + 1); lean_set_st_header(r_, LeanString, 0); lean_to_string(r_)->m_size = lean_to_string(r_)->m_capacity = z_ + 1; \
  lean_to_string(r_)->m_length = lean_string_len(#1) * k_; char* o_ = lean_to_string(r_)->m_data; const char* p_ = lean_string_cstr(#1); \
  if (n_ == 1) __builtin_memset(o_, p_[0], z_); else if (z_) { size_t d_ = n_; __builtin_memcpy(o_, p_, n_); \
  while (d_ < z_) { size_t j_ = d_ < z_ - d_ ? d_ : z_ - d_; __builtin_memcpy(o_ + d_, o_, j_); d_ += j_; } } o_[z_] = 0; r_; })"]
private opaque repTextPrim (s : @& String) (n : USize) : { r : String // r = Ref.rep s n.toNat } := ⟨Ref.rep s n.toNat, rfl⟩
@[noinline] private def repTextU (s : @& String) (n : USize) : String := (repTextPrim s n).1
/-- `s`, `n` times. -/
def repText (s : String) (n : Nat) : String := repTextU s n.toUSize
theorem repText_eq (s : String) (n : Nat) (h : n < USize.size) : repText s n = Ref.rep s n := by
  unfold repText repTextU; rw [(repTextPrim s n.toUSize).2, USize.toNat_ofNat_of_lt' h]
/-- `n` bytes `x`. -/
def repByte (n : Nat) (x : UInt8) : ByteArray := repU ⟨#[x]⟩ n.toUSize

-- writes: an array that nothing else has, which `Cell.modify` puts back
@[extern c inline "({ lean_object* a_ = lean_ensure_exclusive_array(#2); size_t i_ = #3, n_ = lean_array_size(a_) - 1; lean_object** p_ = lean_array_cptr(a_); lean_object* v_ = p_[i_]; \
  __builtin_memmove(p_ + i_, p_ + i_ + 1, (n_ - i_) * sizeof(void*)); lean_to_array(a_)->m_size = n_; lean_dec(v_); a_; })"]
private opaque erasePrim {α : Type} (a : Array α) (i : USize) : Array α
@[noinline] private def eraseU {α : Type} (a : Array α) (i : USize) : Array α := erasePrim a i
/-- `Array.eraseIdxIfInBounds`, which exchanges elements one by one, in one move. -/
def arrErase {α : Type} (a : Array α) (i : Nat) : Array α := if i < a.size then eraseU a i.toUSize else a
-- writes: an array that nothing else has, which `Cell.modify` puts back
@[extern c inline "({ size_t i_ = #3, n_ = lean_array_size(#2); lean_object* v_ = #4; lean_object* a_ = lean_array_push(#2, v_); lean_object** p_ = lean_array_cptr(a_); \
  __builtin_memmove(p_ + i_ + 1, p_ + i_, (n_ - i_) * sizeof(void*)); p_[i_] = v_; a_; })"]
private opaque insertPrim {α : Type} (a : Array α) (i : USize) (v : α) : Array α
@[noinline] private def insertU {α : Type} (a : Array α) (i : USize) (v : α) : Array α := insertPrim a i v
/-- `Array.insertIdxIfInBounds` in one move. -/
def arrInsert {α : Type} (a : Array α) (i : Nat) (v : α) : Array α := if i ≤ a.size then insertU a i.toUSize v else a

-- writes: an array that nothing else has, which `Cell.modify` puts back
@[extern c inline "({ lean_object* a_ = #2; size_t i_ = #3, j_ = #4; lean_object* x_ = (lean_object*)#5; size_t m_ = lean_array_size(x_), n_ = lean_array_size(a_), t_ = n_ - (j_ - i_) + m_; \
  if (!lean_is_exclusive(a_) || lean_array_capacity(a_) < t_) { lean_object* r_ = lean_alloc_array(t_, t_ > n_ ? t_ + t_ / 4 + 4 : t_); lean_object** p_ = lean_array_cptr(a_); lean_object** q_ = lean_array_cptr(r_); \
    if (lean_is_exclusive(a_)) { __builtin_memcpy(q_, p_, i_ * sizeof(void*)); __builtin_memcpy(q_ + i_ + m_, p_ + j_, (n_ - j_) * sizeof(void*)); for (size_t k_ = i_; k_ < j_; k_++) lean_dec(p_[k_]); lean_to_array(a_)->m_size = 0; } \
    else { for (size_t k_ = 0; k_ < i_; k_++) { lean_inc(p_[k_]); q_[k_] = p_[k_]; } for (size_t k_ = j_; k_ < n_; k_++) { lean_inc(p_[k_]); q_[i_ + m_ + k_ - j_] = p_[k_]; } } \
    for (size_t k_ = 0; k_ < m_; k_++) { lean_object* v_ = lean_array_get_core(x_, k_); lean_inc(v_); q_[i_ + k_] = v_; } lean_dec(a_); a_ = r_; } \
  else { lean_object** p_ = lean_array_cptr(a_); for (size_t k_ = i_; k_ < j_; k_++) lean_dec(p_[k_]); __builtin_memmove(p_ + i_ + m_, p_ + j_, (n_ - j_) * sizeof(void*)); \
    for (size_t k_ = 0; k_ < m_; k_++) { lean_object* v_ = lean_array_get_core(x_, k_); lean_inc(v_); p_[i_ + k_] = v_; } lean_to_array(a_)->m_size = t_; } a_; })"]
private opaque splicePrim {α : Type} (a : Array α) (i j : USize) (xs : @& Array α) : Array α
@[noinline] private def spliceU {α : Type} (a : Array α) (i j : USize) (xs : @& Array α) : Array α := splicePrim a i j xs
/-- `a` with `xs` in the place of the elements from `i` to `j`, changed in place if nothing else holds it. -/
def arrSplice {α : Type} (a : Array α) (i j : Nat) (xs : Array α) : Array α :=
  if i ≤ j && j ≤ a.size then spliceU a i.toUSize j.toUSize xs else a

-- writes: an array that nothing else has, which `Cell.modify` puts back
@[extern c inline "({ lean_object* a_ = #1; size_t i_ = #2, j_ = #3; lean_object* x_ = (lean_object*)#4; size_t m_ = lean_sarray_size(x_), n_ = lean_sarray_size(a_), t_ = n_ - (j_ - i_) + m_; uint8_t* p_ = lean_sarray_cptr(a_); \
  if (!lean_is_exclusive(a_) || lean_sarray_capacity(a_) < t_ || t_ < lean_sarray_capacity(a_) / 2) { lean_object* r_ = lean_alloc_sarray(1, t_, t_ > n_ ? t_ + t_ / 4 + 16 : t_); uint8_t* q_ = lean_sarray_cptr(r_); \
    __builtin_memcpy(q_, p_, i_); __builtin_memcpy(q_ + i_, lean_sarray_cptr(x_), m_); __builtin_memcpy(q_ + i_ + m_, p_ + j_, n_ - j_); lean_dec(a_); a_ = r_; } \
  else { __builtin_memmove(p_ + i_ + m_, p_ + j_, n_ - j_); __builtin_memcpy(p_ + i_, lean_sarray_cptr(x_), m_); lean_to_sarray(a_)->m_size = t_; } a_; })"]
private opaque spliceBPrim (a : ByteArray) (i j : USize) (xs : @& ByteArray) : ByteArray
@[noinline] private def spliceBU (a : ByteArray) (i j : USize) (xs : @& ByteArray) : ByteArray := spliceBPrim a i j xs
/-- `arrSplice` for bytes. When less than half of the room is still used, the rest goes back, as with a bytearray of CPython. -/
def bytesSplice (a : ByteArray) (i j : Nat) (xs : ByteArray) : ByteArray :=
  if i ≤ j && j ≤ a.size then spliceBU a i.toUSize j.toUSize xs else a

/-- An element read at once: a pure `a[i]!` may be put off by the compiler, which keeps the whole array, and has it copied at the next change. -/
@[noinline] def readAt {α : Type} [Inhabited α] (a : Array α) (i : Nat) : BaseIO α := return a[i]!

@[extern c inline "({ const char* p_ = lean_string_cstr(#1); size_t n_ = lean_string_size(#1) - 1, i_ = 0; while (i_ < n_ && (unsigned char)(p_[i_] - '0') < 10) i_++; (uint8_t)(n_ && i_ == n_); })"]
private opaque digitsPrim (s : @& String) : Bool
@[extern c inline "({ const char* p_ = lean_string_cstr(#1); size_t i_ = #2, e_ = #3; uint64_t r_ = 0; for (; i_ < e_; i_++) r_ = r_ * 10 + (uint64_t)(p_[i_] - '0'); r_; })"]
private opaque chunkPrim (s : @& String) (lo hi : USize) : UInt64
@[noinline] private def chunk (s : @& String) (lo hi : USize) : UInt64 := chunkPrim s lo hi
@[noinline] private def digitsOnly (s : @& String) : Bool := digitsPrim s
/-- Value of the decimal digits from `lo` to `hi`, by halves when there are many. -/
private partial def decNat (s : @& String) (lo hi : Nat) : Nat :=
  if hi - lo ≤ 18 then (chunk s lo.toUSize hi.toUSize).toNat
  else if hi - lo ≤ 360 then row (lo + (hi - lo) % 18) (chunk s lo.toUSize (lo + (hi - lo) % 18).toUSize).toNat
  else let k := (hi - lo) / 2; decNat s lo (hi - k) * 10 ^ k + decNat s (hi - k) hi
where
  row (i n : Nat) : Nat := if i ≥ hi then n else row (i + 18) (n * 1000000000000000000 + (chunk s i.toUSize (i + 18).toUSize).toNat)
/-- Value of a text made only of ASCII decimal digits. -/
def plainNat? (s : String) : Option Nat := if digitsOnly s then some (decNat s 0 s.utf8ByteSize) else none

/-- The value of a few plain digits in a base from 2 to 36, `none` for anything else: too many of them, signs, spaces, underscores. -/
def smallNat? (b : ByteArray) (base : Nat) : Option Nat :=
  let bits := if base ≤ 2 then 1 else if base ≤ 4 then 2 else if base ≤ 8 then 3 else if base ≤ 16 then 4 else if base ≤ 32 then 5 else 6
  if b.size == 0 || b.size * bits > 63 then none else go b.size 0 0
where
  go (left i : Nat) (a : UInt64) : Option Nat :=
    match left with
    | 0 => some a.toNat
    | left + 1 =>
      let c := b.get! i
      let d := if c < 58 then c - 48 else (c ||| 32) - 87
      -- what is no digit has become a large number, or a letter's value under a digit's place
      if d.toNat < base && (c ≥ 48 && c < 58 || c ≥ 65 && d ≥ 10) then go left (i + 1) (a * base.toUInt64 + d.toUInt64) else none

-- ============================================================
-- Bytes by a table of 256
-- ============================================================

/-- The bytes for which `p` holds are 1. -/
def byteSet (p : UInt8 → Bool) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 256
  for i in [0:256] do b := b.push (if p i.toUInt8 then 1 else 0)
  return b
def byteTable (f : UInt8 → UInt8) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity 256
  for i in [0:256] do b := b.push (f i.toUInt8)
  return b
@[extern c inline "({ size_t n_ = lean_sarray_size(#1); const uint8_t* p_ = lean_sarray_cptr(#1); const uint8_t* t_ = lean_sarray_cptr(#2); lean_object* r_ = lean_alloc_sarray(1, n_, n_); uint8_t* o_ = lean_sarray_cptr(r_); \
  for (size_t i_ = 0; i_ < n_; i_++) o_[i_] = t_[p_[i_]]; r_; })"]
private opaque mapPrim (b t : @& ByteArray) : ByteArray
@[extern c inline "({ size_t n_ = lean_string_size(#1); const uint8_t* p_ = (const uint8_t*)lean_string_cstr(#1); const uint8_t* t_ = lean_sarray_cptr(#2); lean_object* r_ = lean_alloc_object(sizeof(lean_string_object) + n_); \
  lean_set_st_header(r_, LeanString, 0); lean_to_string(r_)->m_size = n_; lean_to_string(r_)->m_capacity = n_; lean_to_string(r_)->m_length = n_ - 1; uint8_t* o_ = (uint8_t*)lean_to_string(r_)->m_data; \
  for (size_t i_ = 0; i_ + 1 < n_; i_++) o_[i_] = t_[p_[i_]]; o_[n_ - 1] = 0; r_; })"]
private opaque mapTextPrim (s : @& String) (t : @& ByteArray) : String
/-- Each byte replaced by its entry in a table of 256. -/
@[noinline] def mapBytes (b t : @& ByteArray) : ByteArray := mapPrim b t
/-- The same for a text; it and the table's entries for its characters must be ASCII. -/
@[noinline] def mapText (s : @& String) (t : @& ByteArray) : String := mapTextPrim s t

@[extern c inline "({ size_t n_ = lean_sarray_size(#1), i_ = #3; const uint8_t* p_ = lean_sarray_cptr(#1); const uint8_t* t_ = lean_sarray_cptr(#2); while (i_ < n_ && t_[p_[i_]] == #4) i_++; i_; })"]
private opaque skipPrim (b t : @& ByteArray) (i : USize) (x : UInt8) : USize
@[extern c inline "({ size_t i_ = #3; const uint8_t* p_ = lean_sarray_cptr(#1); const uint8_t* t_ = lean_sarray_cptr(#2); while (i_ > 0 && t_[p_[i_ - 1]] == #4) i_--; i_; })"]
private opaque backPrim (b t : @& ByteArray) (i : USize) (x : UInt8) : USize
@[noinline] private def skipU (b t : @& ByteArray) (i : USize) (x : UInt8) : USize := skipPrim b t i x
@[noinline] private def backU (b t : @& ByteArray) (i : USize) (x : UInt8) : USize := backPrim b t i x
@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1); const uint8_t* t_ = lean_sarray_cptr(#2); size_t n_ = lean_sarray_size(#1), k_ = 0; uint8_t w_ = 1; \
  for (size_t i_ = 0; i_ < n_; i_++) { uint8_t x_ = t_[p_[i_]]; k_ += #3 ? w_ & (x_ ^ 1) : x_; w_ = x_; } k_; })"]
private opaque countPrim (b t : @& ByteArray) (runs : Bool) : USize
/-- How many bytes of the class `t` there are, or how many runs of others. -/
@[noinline] def countClass (b t : @& ByteArray) (runs : Bool) : Nat := (countPrim b t runs).toNat
/-- First place from `i` on whose entry in the table is not `x`, or the end. -/
def skipClass (b t : ByteArray) (i : Nat) (x : UInt8 := 1) : Nat := (skipU b t i.toUSize x).toNat
/-- Least `k` such that all from `k` to `e` have the entry `x`. -/
def backClass (b t : ByteArray) (e : Nat) (x : UInt8 := 1) : Nat := (backU b t (min e b.size).toUSize x).toNat
/-- Are all entries 1? -/
def allClass (b t : ByteArray) : Bool := skipClass b t 0 == b.size
def anyClass (b t : ByteArray) : Bool := skipClass b t 0 0 != b.size
def asciiTable : ByteArray := byteSet (· < 128)

-- ============================================================
-- Pieces
-- ============================================================

@[extern c inline "({ const char* p_ = (const char*)lean_sarray_cptr(#1) + #2; size_t n_ = #3 - #2, l_ = 0; for (size_t i_ = 0; i_ < n_; i_++) l_ += (p_[i_] & 0xC0) != 0x80; lean_mk_string_unchecked(p_, n_, l_); })"]
private opaque textPrim (b : @& ByteArray) (lo hi : USize) : String
@[noinline] private def textU (b : @& ByteArray) (lo hi : USize) : String := textPrim b lo hi
/-- The text in the bytes from `lo` to `hi`, known to be UTF-8 that is cut between characters. -/
def textAt (b : ByteArray) (lo hi : Nat) : String := if lo < hi && hi ≤ b.size then textU b lo.toUSize hi.toUSize else ""

-- What follows in C is `opaque`. What is believed of it stands in its type, in the words of `Ref.lean`, and in a theorem beside it; where there is none, only the comment says it.
-- `LeanPythonTest/Texts.lean` compares it with the reference, `tests/conformance/text_positions.py` with lists of characters.
-- characters begin at the bytes that are not 10xxxxxx; eight bytes are looked at together
@[extern c inline "({ const uint8_t* p_ = (const uint8_t*)lean_string_cstr(#1); size_t i_ = #2, e_ = #3, l_ = 0; \
  for (; i_ + 8 <= e_; i_ += 8) { uint64_t x_; __builtin_memcpy(&x_, p_ + i_, 8); l_ += ((~x_ >> 7 | x_ >> 6) & 0x0101010101010101ull) * 0x0101010101010101ull >> 56; } \
  for (; i_ < e_; i_++) l_ += (p_[i_] & 0xC0) != 0x80; l_; })"]
private opaque charsPrim (s : @& String) (lo hi : USize) :
    { r : USize // ∀ i j, Ref.Fits s → Ref.IsOffset s i lo → Ref.IsOffset s j hi → i ≤ j → r.toNat = j - i } :=
  ⟨Ref.count s lo hi, fun _ _ f a b _ => Ref.count_ok f a b⟩
/-- Number of characters between two offsets. -/
@[noinline] def charsIn (s : @& String) (lo hi : USize) : USize := (charsPrim s lo hi).1
theorem charsIn_eq {s : String} {lo hi : USize} {i j : Nat} (f : Ref.Fits s) (a : Ref.IsOffset s i lo) (b : Ref.IsOffset s j hi) (le : i ≤ j) :
    (charsIn s lo hi).toNat = j - i := (charsPrim s lo hi).2 i j f a b le
@[extern c inline "({ const uint8_t* p_ = (const uint8_t*)lean_string_cstr(#1); size_t z_ = lean_string_size(#1) - 1, i_ = #2, k_ = #3; \
  for (; i_ + 8 <= z_; i_ += 8) { uint64_t x_; __builtin_memcpy(&x_, p_ + i_, 8); size_t c_ = ((~x_ >> 7 | x_ >> 6) & 0x0101010101010101ull) * 0x0101010101010101ull >> 56; if (c_ > k_) break; k_ -= c_; } \
  for (; i_ < z_; i_++) if ((p_[i_] & 0xC0) != 0x80) { if (!k_) break; k_--; } i_; })"]
private opaque forthPrim (s : @& String) (i n : USize) :
    { r : USize // ∀ k, Ref.Fits s → Ref.IsOffset s k i → Ref.IsOffset s (min (k + n.toNat) s.length) r } :=
  ⟨Ref.forth s i n, fun _ f a => Ref.forth_ok f n a⟩
/-- Offset of the character that is `n` further than the one at the offset `i`, or the end. -/
@[noinline] def charsForth (s : @& String) (i n : USize) : USize := (forthPrim s i n).1
theorem charsForth_eq {s : String} {i n : USize} {k : Nat} (f : Ref.Fits s) (a : Ref.IsOffset s k i) :
    Ref.IsOffset s (min (k + n.toNat) s.length) (charsForth s i n) := (forthPrim s i n).2 k f a
@[extern c inline "({ const uint8_t* p_ = (const uint8_t*)lean_string_cstr(#1); size_t i_ = #2, k_ = #3; \
  for (; i_ >= 8; i_ -= 8) { uint64_t x_; __builtin_memcpy(&x_, p_ + i_ - 8, 8); size_t c_ = ((~x_ >> 7 | x_ >> 6) & 0x0101010101010101ull) * 0x0101010101010101ull >> 56; if (c_ >= k_) break; k_ -= c_; } \
  while (k_ && i_) { i_--; if ((p_[i_] & 0xC0) != 0x80) k_--; } i_; })"]
private opaque charsBackPrim (s : @& String) (i n : USize) :
    { r : USize // ∀ k, Ref.Fits s → Ref.IsOffset s k i → Ref.IsOffset s (k - n.toNat) r } :=
  ⟨Ref.back s i n, fun _ f a => Ref.back_ok f n a⟩
/-- Offset of the character that is `n` before the offset `i`, or the start. -/
@[noinline] def charsBack (s : @& String) (i n : USize) : USize := (charsBackPrim s i n).1
theorem charsBack_eq {s : String} {i n : USize} {k : Nat} (f : Ref.Fits s) (a : Ref.IsOffset s k i) :
    Ref.IsOffset s (k - n.toNat) (charsBack s i n) := (charsBackPrim s i n).2 k f a
-- the offsets of the characters 0, 32, 64…, each in 8 bytes
@[extern c inline "({ const uint8_t* p_ = (const uint8_t*)lean_string_cstr(#1); size_t z_ = lean_string_size(#1) - 1, n_ = (lean_to_string(#1)->m_length + 31) / 32, c_ = 0; lean_object* r_ = lean_alloc_sarray(1, n_ * 8, n_ * 8); \
  uint64_t* o_ = (uint64_t*)lean_sarray_cptr(r_); size_t k_ = 0; for (size_t i_ = 0; i_ < z_ && k_ < n_; i_++) if ((p_[i_] & 0xC0) != 0x80) { if (!(c_ & 31)) o_[k_++] = i_; c_++; } while (k_ < n_) o_[k_++] = z_; r_; })"]
private opaque placesPrim (s : @& String) : ByteArray
/-- Offsets of every 32nd character of a text. -/
@[noinline] def charPlaces (s : @& String) : ByteArray := placesPrim s
@[extern c inline "(size_t)((const uint64_t*)lean_sarray_cptr(#2))[#3 >> 5]"]
private opaque placePrim (s : @& String) (t : @& ByteArray) (i : USize) :
    { r : USize // Ref.Fits s → t = charPlaces s → i.toNat < s.length → Ref.IsOffset s (i.toNat - (i &&& 31).toNat) r } :=
  ⟨(Ref.offs s.toList (i.toNat - (i &&& 31).toNat)).toUSize, fun f _ h => Ref.isOffset f (by rw [String.length_toList]; omega)⟩
/-- Offset of the character `i`, which must be one of the text's, with its `charPlaces`. -/
@[noinline] def placeIn (s : @& String) (t : @& ByteArray) (i : USize) : USize := charsForth s (placePrim s t i).1 (i &&& 31)
theorem placeIn_eq {s : String} {i : USize} (f : Ref.Fits s) (h : i.toNat < s.length) : Ref.IsOffset s i.toNat (placeIn s (charPlaces s) i) := by
  have a := charsForth_eq (n := i &&& 31) f ((placePrim s (charPlaces s) i).2 f rfl h)
  have le : (i &&& 31).toNat ≤ i.toNat := by rw [USize.toNat_and]; exact Nat.and_le_left
  rwa [Nat.sub_add_cancel le, Nat.min_eq_left (Nat.le_of_lt h)] at a

@[extern c inline "lean_mk_string_unchecked(lean_string_cstr(#1) + #2, #3 - #2, #4)"]
private opaque cutPrim (s : @& String) (lo hi n : USize) :
    { r : String // ∀ i j, Ref.IsOffset s i lo → Ref.IsOffset s j hi → i ≤ j → n.toNat = j - i → r = Ref.part s i j } :=
  ⟨Ref.cut s lo hi, fun i j a b _ _ => Ref.cut_eq s lo hi i j a b⟩
/-- The `n` characters between two offsets. -/
@[noinline] def textCut (s : @& String) (lo hi n : USize) : String := (cutPrim s lo hi n).1
/-- What is believed of the C above: from the offset of the character `i` to that of `j`, it gives the characters from `i` to `j`. Nothing is said of other offsets, nor of another `n`. -/
theorem textCut_eq {s : String} {lo hi n : USize} {i j : Nat} (a : Ref.IsOffset s i lo) (b : Ref.IsOffset s j hi) (le : i ≤ j) (h : n.toNat = j - i) :
    textCut s lo hi n = Ref.part s i j := (cutPrim s lo hi n).2 i j a b le h
/-- `n` characters from the character `i`. -/
def charSlice (s : String) (i n : Nat) : String :=
  let a := charsForth s 0 i.toUSize
  let b := charsForth s a n.toUSize
  textCut s a b (charsIn s a b)
@[extern c inline "(uint8_t)(#3 <= #4 && lean_string_size(#2) - 1 <= #4 - #3 && __builtin_memcmp(lean_string_cstr(#1) + #3, lean_string_cstr(#2), lean_string_size(#2) - 1) == 0)"]
private opaque beginsPrim (s p : @& String) (lo hi : USize) :
    { r : Bool // (hi < lo → r = false) ∧ ∀ i j, Ref.IsOffset s i lo → Ref.IsOffset s j hi → r = Ref.begins s p i j } :=
  ⟨Ref.beginsAt s p lo hi, fun h => by simp [Ref.beginsAt, USize.not_le.mpr h], fun _ _ a b => Ref.beginsAt_ok a b⟩
/-- Does `p` stand at the offset `lo` of `s`, and end at `hi` or before? No if `lo > hi`. -/
@[noinline] def textBegins (s p : @& String) (lo hi : USize) : Bool := (beginsPrim s p lo hi).1
theorem textBegins_eq {s p : String} {lo hi : USize} {i j : Nat} (a : Ref.IsOffset s i lo) (b : Ref.IsOffset s j hi) :
    textBegins s p lo hi = Ref.begins s p i j := (beginsPrim s p lo hi).2.2 i j a b
theorem textBegins_none (s p : String) {lo hi : USize} (h : hi < lo) : textBegins s p lo hi = false := (beginsPrim s p lo hi).2.1 h
@[extern c inline "(uint8_t)(#3 <= #4 && lean_string_size(#2) - 1 <= #4 - #3 && __builtin_memcmp(lean_string_cstr(#1) + #4 - (lean_string_size(#2) - 1), lean_string_cstr(#2), lean_string_size(#2) - 1) == 0)"]
private opaque endsPrim (s p : @& String) (lo hi : USize) :
    { r : Bool // (hi < lo → r = false) ∧ ∀ i j, Ref.IsOffset s i lo → Ref.IsOffset s j hi → r = Ref.ends s p i j } :=
  ⟨Ref.endsAt s p lo hi, fun h => by simp [Ref.endsAt, USize.not_le.mpr h], fun _ _ a b => Ref.endsAt_ok a b⟩
/-- Does `p` end at the offset `hi` of `s`, and begin at `lo` or after? No if `lo > hi`. -/
@[noinline] def textEnds (s p : @& String) (lo hi : USize) : Bool := (endsPrim s p lo hi).1
theorem textEnds_eq {s p : String} {lo hi : USize} {i j : Nat} (a : Ref.IsOffset s i lo) (b : Ref.IsOffset s j hi) :
    textEnds s p lo hi = Ref.ends s p i j := (endsPrim s p lo hi).2.2 i j a b
theorem textEnds_none (s p : String) {lo hi : USize} (h : hi < lo) : textEnds s p lo hi = false := (endsPrim s p lo hi).2.1 h
@[extern c inline "({ const char* s_ = lean_string_cstr(#1); const char* p_ = lean_string_cstr(#2); size_t m_ = lean_string_size(#2) - 1, r_ = (size_t)-1; if (m_ <= #4 - #3) \
  for (size_t i_ = #4 - m_ + 1; i_ > #3; i_--) if ((!m_ || (s_[i_ - 1] == p_[0] && s_[i_ + m_ - 2] == p_[m_ - 1])) && __builtin_memcmp(s_ + i_ - 1, p_, m_) == 0) { r_ = i_ - 1; break; } r_; })"]
private opaque textLastPrim (s p : @& String) (lo hi : USize) :
    { r : USize // ∀ i j, Ref.Fits s → Ref.IsOffset s i lo → Ref.IsOffset s j hi → i ≤ j → Ref.Found s (Ref.rfind s p i j) r } :=
  ⟨Ref.rfindAt s p lo hi, fun _ _ f a b _ => Ref.rfindAt_ok f a b⟩
/-- Offset of the last place of `p` between two offsets of `s`, by trying each, as CPython's `rfind` does: both take long when each place but the middle of a long `p` fits; -1 when there is none. -/
@[noinline] def textLast (s p : @& String) (lo hi : USize) : USize := (textLastPrim s p lo hi).1
theorem textLast_eq {s p : String} {lo hi : USize} {i j : Nat} (f : Ref.Fits s) (a : Ref.IsOffset s i lo) (b : Ref.IsOffset s j hi) (le : i ≤ j) :
    Ref.Found s (Ref.rfind s p i j) (textLast s p lo hi) := (textLastPrim s p lo hi).2 i j f a b le
-- writes: a text that nothing else has, which `Cell.modify` puts back
@[extern c inline "({ lean_object* a_ = #1; size_t i_ = #2, j_ = #3; lean_object* x_ = (lean_object*)#4; size_t m_ = lean_string_size(x_) - 1, n_ = lean_string_size(a_), t_ = n_ - (j_ - i_) + m_, l_ = #5; const char* p_ = lean_string_cstr(a_); \
  if (!lean_is_exclusive(a_) || lean_string_capacity(a_) < t_) { size_t c_ = t_ > n_ ? t_ + t_ / 4 + 16 : t_; lean_object* r_ = lean_alloc_object(sizeof(lean_string_object) + c_); lean_set_st_header(r_, LeanString, 0); \
    lean_to_string(r_)->m_capacity = c_; char* q_ = lean_to_string(r_)->m_data; __builtin_memcpy(q_, p_, i_); __builtin_memcpy(q_ + i_, lean_string_cstr(x_), m_); __builtin_memcpy(q_ + i_ + m_, p_ + j_, n_ - j_); lean_dec(a_); a_ = r_; } \
  else { char* q_ = lean_to_string(a_)->m_data; __builtin_memmove(q_ + i_ + m_, q_ + j_, n_ - j_); __builtin_memcpy(q_ + i_, lean_string_cstr(x_), m_); } \
  lean_to_string(a_)->m_size = t_; lean_to_string(a_)->m_length = l_; a_; })"]
private opaque textSplicePrim (s : String) (i j : USize) (t : @& String) (n : USize) : String
/-- `s` with `t` in the place of the bytes from `i` to `j`, changed in place if nothing else holds it; it has `n` characters then. -/
@[noinline] def textSplice (s : String) (i j : USize) (t : @& String) (n : USize) : String := textSplicePrim s i j t n

@[extern c inline "({ size_t n_ = #4, i_ = #2, d_ = #3; const uint8_t* p_ = lean_sarray_cptr(#1); lean_object* r_ = lean_alloc_sarray(1, n_, n_); uint8_t* o_ = lean_sarray_cptr(r_); for (size_t k_ = 0; k_ < n_; k_++, i_ += d_) o_[k_] = p_[i_]; r_; })"]
private opaque pickPrim (b : @& ByteArray) (i step n : USize) : ByteArray
@[noinline] private def pickU (b : @& ByteArray) (i step n : USize) : ByteArray := pickPrim b i step n
/-- `n` bytes from `i`, `step` apart; all must be inside. -/
def pickBytes (b : ByteArray) (i step : Int) (n : Nat) : ByteArray := if n == 0 then .empty else pickU b i.toInt64.toUInt64.toUSize step.toInt64.toUInt64.toUSize n.toUSize
@[extern c inline "({ size_t n_ = #5, i_ = #3, d_ = #4; lean_object** p_ = lean_array_cptr(#2); lean_object* r_ = lean_alloc_array(n_, n_); lean_object** o_ = lean_array_cptr(r_); for (size_t k_ = 0; k_ < n_; k_++, i_ += d_) { o_[k_] = p_[i_]; lean_inc(o_[k_]); } r_; })"]
private opaque pickArrPrim {α : Type} (b : @& Array α) (i step n : USize) : Array α
@[noinline] private def pickArrU {α : Type} (b : @& Array α) (i step n : USize) : Array α := pickArrPrim b i step n
/-- `n` elements from `i`, `step` apart; all must be inside. -/
def pickArr {α : Type} (b : Array α) (i step : Int) (n : Nat) : Array α := if n == 0 then #[] else pickArrU b i.toInt64.toUInt64.toUSize step.toInt64.toUInt64.toUSize n.toUSize

@[extern c inline "(uint8_t)(__builtin_memcmp(lean_sarray_cptr(#1) + #3, lean_sarray_cptr(#2), lean_sarray_size(#2)) == 0)"]
private opaque standsPrim (s p : @& ByteArray) (i : USize) : Bool
@[noinline] private def standsU (s p : @& ByteArray) (i : USize) : Bool := standsPrim s p i
/-- Does `p` stand at offset `i` of `s`? -/
def stands (s p : ByteArray) (i : Nat) : Bool := i + p.size ≤ s.size && standsU s p i.toUSize
@[extern c inline "({ const uint8_t* s_ = lean_sarray_cptr(#1); const uint8_t* p_ = lean_sarray_cptr(#2); size_t m_ = lean_sarray_size(#2), i_ = #3 + 1; while (i_ > 0 && !((m_ == 0 || s_[i_ - 1] == p_[0]) && __builtin_memcmp(s_ + i_ - 1, p_, m_) == 0)) i_--; i_ - 1; })"]
private opaque lastPrim (s p : @& ByteArray) (i : USize) : USize
@[noinline] private def lastU (s p : @& ByteArray) (i : USize) : USize := lastPrim s p i
/-- Last place at `i` or before where `p` stands in `s`, by trying each. -/
def lastAt (s p : ByteArray) (i : Nat) : Option Nat :=
  if p.size > s.size then none else
  let r := lastU s p (min i (s.size - p.size)).toUSize
  if r == (0 : USize) - 1 then none else some r.toNat

-- ============================================================
-- Latin-1 and hexadecimal
-- ============================================================

@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1), h_ = 0; for (size_t i_ = 0; i_ < n_; i_++) h_ += p_[i_] >> 7; size_t z_ = n_ + h_ + 1; lean_object* r_ = lean_alloc_object(sizeof(lean_string_object) + z_); \
  lean_set_st_header(r_, LeanString, 0); lean_to_string(r_)->m_size = z_; lean_to_string(r_)->m_capacity = z_; lean_to_string(r_)->m_length = n_; uint8_t* o_ = (uint8_t*)lean_to_string(r_)->m_data; \
  if (!h_) __builtin_memcpy(o_, p_, n_); else for (size_t i_ = 0, k_ = 0; i_ < n_; i_++) { uint8_t c_ = p_[i_]; if (c_ < 128) o_[k_++] = c_; else { o_[k_++] = 0xC0 | c_ >> 6; o_[k_++] = 0x80 | (c_ & 63); } } o_[z_ - 1] = 0; r_; })"]
private opaque latin1Prim (b : @& ByteArray) : String
/-- Each byte as the character of its number. -/
@[noinline] def latin1 (b : @& ByteArray) : String := latin1Prim b
@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1), z_ = 2 * n_ + 1; lean_object* r_ = lean_alloc_object(sizeof(lean_string_object) + z_); \
  lean_set_st_header(r_, LeanString, 0); lean_to_string(r_)->m_size = z_; lean_to_string(r_)->m_capacity = z_; lean_to_string(r_)->m_length = z_ - 1; char* o_ = lean_to_string(r_)->m_data; \
  for (size_t i_ = 0; i_ < n_; i_++) { o_[2 * i_] = \"0123456789abcdef\"[p_[i_] >> 4]; o_[2 * i_ + 1] = \"0123456789abcdef\"[p_[i_] & 15]; } o_[z_ - 1] = 0; r_; })"]
private opaque hexPrim (b : @& ByteArray) : String
/-- Two hexadecimal digits for each byte. -/
@[noinline] def hexStr (b : @& ByteArray) : String := hexPrim b
@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1); size_t n_ = lean_sarray_size(#1), i_ = 0; lean_object* r_ = lean_alloc_sarray(1, n_ / 2, n_ / 2); uint8_t* o_ = lean_sarray_cptr(r_); int ok_ = n_ % 2 == 0; \
  for (; ok_ && i_ < n_; i_++) { uint8_t c_ = p_[i_]; int v_ = c_ >= '0' && c_ <= '9' ? c_ - '0' : (c_ | 32) >= 'a' && (c_ | 32) <= 'f' ? (c_ | 32) - 87 : -1; if (v_ < 0) ok_ = 0; else if (i_ % 2 == 0) o_[i_ / 2] = v_ << 4; else o_[i_ / 2] |= v_; } \
  lean_object* q_; if (ok_) { q_ = lean_alloc_ctor(1, 1, 0); lean_ctor_set(q_, 0, r_); } else { lean_dec(r_); q_ = lean_box(0); } q_; })"]
private opaque unhexPrim (b : @& ByteArray) : Option ByteArray
/-- The bytes that pairs of hexadecimal digits give, if there is nothing else. -/
@[noinline] def unhex? (b : @& ByteArray) : Option ByteArray := unhexPrim b

@[extern c inline "(uint8_t)(lean_sarray_size(#1) && __builtin_memchr(lean_sarray_cptr(#1), (int)#2, lean_sarray_size(#1)) != 0)"]
private opaque hasByteBPrim (b : @& ByteArray) (x : UInt8) : Bool
/-- Is the byte `x` in `b`? -/
@[noinline] def hasByteB (b : @& ByteArray) (x : UInt8) : Bool := hasByteBPrim b x
@[extern c inline "({ size_t n_ = lean_sarray_size(#1); const uint8_t* p_ = lean_sarray_cptr(#1); lean_object* r_ = lean_alloc_sarray(1, 256, 256); uint8_t* o_ = lean_sarray_cptr(r_); __builtin_memset(o_, 0, 256); for (size_t i_ = 0; i_ < n_; i_++) o_[p_[i_]] = 1; r_; })"]
private opaque usedPrim (b : @& ByteArray) : ByteArray
/-- Table of the bytes that `b` holds. -/
@[noinline] def usedBytes (b : @& ByteArray) : ByteArray := usedPrim b

-- ============================================================
-- Numbers in bytes
-- ============================================================

@[extern c inline "({ const uint8_t* p_ = lean_sarray_cptr(#1) + #2; size_t k_ = #3; uint64_t r_ = 0; if (#4) for (size_t i_ = 0; i_ < k_; i_++) r_ = r_ << 8 | p_[i_]; else for (size_t i_ = k_; i_ > 0; i_--) r_ = r_ << 8 | p_[i_ - 1]; r_; })"]
private opaque wordPrim (b : @& ByteArray) (i k : USize) (big : Bool) : UInt64
/-- Number written by `k` bytes from `i` on, 8 at most, which must be inside. -/
@[noinline] def wordAt (b : @& ByteArray) (i k : USize) (big : Bool) : UInt64 := wordPrim b i k big
/-- Number written by the bytes from `lo` to `hi`, which must be inside; by halves. -/
partial def natAt (b : ByteArray) (lo hi : Nat) (big : Bool) : Nat :=
  if hi - lo ≤ 8 then (wordAt b lo.toUSize (hi - lo).toUSize big).toNat else
  let h := (hi - lo + 7) / 16 * 8
  if big then (natAt b lo (hi - h) big <<< (8 * h)) ||| natAt b (hi - h) hi big
  else (natAt b (lo + h) hi big <<< (8 * h)) ||| natAt b lo (lo + h) big
@[extern c inline "({ lean_object* o_ = #1; uint64_t w_ = #2; size_t k_ = #3; for (size_t i_ = 0; i_ < k_; i_++) o_ = lean_byte_array_push(o_, (uint8_t)(w_ >> 8 * (#4 ? k_ - 1 - i_ : i_))); o_; })"]
private opaque putPrim (out : ByteArray) (w : UInt64) (k : USize) (big : Bool) : ByteArray
/-- The low `k` bytes of `w`, 8 at most, added to `out`. -/
@[noinline] def putWord (out : ByteArray) (w : UInt64) (k : USize) (big : Bool) : ByteArray := putPrim out w k big
/-- The low `k` bytes of a number added to `out`. -/
partial def putNat (m k : Nat) (big : Bool) (out : ByteArray) : ByteArray :=
  if k > 8 then
    let h := (k + 7) / 16 * 8
    if big then putNat (m % 2 ^ (8 * h)) h big (putNat (m >>> (8 * h)) (k - h) big out)
    else putNat (m >>> (8 * h)) (k - h) big (putNat (m % 2 ^ (8 * h)) h big out)
  else putWord out m.toUInt64 k.toUSize big

/- A text in fewer bytes, as LZ4 does: what was there before, up to 65,535 bytes back, is named by its distance and its length. Python sources take 0.37 of their
size. First 16 bytes: the size in bytes, the number of characters. Then, for each piece: a byte, the number of plain
bytes (4 bits) and the length of the copy less 4 (4 bits), 15 being continued in the bytes that follow; the plain bytes; the distance, 2 bytes. The last piece has no copy. -/
namespace Pack
/-- The byte at `i`, 0 after the end. -/
@[inline] def byte (b : @& ByteArray) (i : USize) : UInt8 :=
  if h : i < b.usize then b.uget i (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) (Nat.mod_le ..)) else 0
/-- The first offset from `i` on, up to `lim`, whose byte is not that at the same distance from `k`. -/
partial def equalTo (b : @& ByteArray) (k i lim : USize) : USize :=
  if i < lim && byte b k == byte b i then equalTo b (k + 1) (i + 1) lim else i
-- Where five bytes were seen last: `head`, by a number made of them, the place after it, 0 for none; `back`, by the last 16 bits of a place, how far before it
-- another one with the same number was, 0 for too far.
/-- The five bytes from `i` on, in the high bits. `next` has them for `i` when `w` was for `i - 1`. -/
@[inline] def next (b : @& ByteArray) (w : UInt64) (i : USize) : UInt64 := ((w >>> 8) &&& (0xFFFFFFFFFF000000 : UInt64)) ||| ((byte b (i + 4)).toUInt64 <<< 56)
@[inline] def first (b : @& ByteArray) (i : USize) : UInt64 := next b (next b (next b (next b (next b 0 (i - 4)) (i - 3)) (i - 2)) (i - 1)) i
@[inline] def slot (w : UInt64) : Nat := ((w * 889523592379) >>> 50).toNat
/-- What `back` gets for the place `i`, when `c` was in `head`. -/
@[inline] def far (c i : USize) : Nat := if c != 0 && i + 1 - c < 65536 then (i + 1 - c).toNat else 0
/-- The longest of four places where `i` stood before: how much longer than 0, and in the 32 bits above, that place plus 1. -/
partial def best (b : @& ByteArray) (back : @& Array Nat) (i lim k tries r : USize) : USize :=
  if tries == 0 || i + 1 - k ≥ 65536 then r else
  let l := equalTo b (k - 1) i lim - i
  let r := if l > (r &&& 0xFFFFFFFF) then (k <<< (32 : USize)) ||| l else r
  let d := back[((k - 1) &&& 65535).toNat]!
  if d == 0 then r else best b back i lim (k - d.toUSize) (tries - 1) r
/-- What a number has beyond 15. -/
partial def more (o : ByteArray) (z : USize) : ByteArray := if z ≥ 255 then more (o.push 255) (z - 255) else o.push z.toUInt8
def nat8 (o : ByteArray) (n : Nat) : ByteArray := (List.range 8).foldl (fun o i => o.push (n >>> (8 * i)).toUInt8) o
/-- A piece: the plain bytes from `a` to `i`; then the copy of `len` bytes, `far` before, if `len` is not 0. -/
def piece (b : @& ByteArray) (o : ByteArray) (a i len far : USize) : ByteArray :=
  let p := i - a
  let m := if len == 0 then 0 else len - 4
  let o := o.push ((min p 15).toUInt8 <<< 4 ||| (min m 15).toUInt8)
  let o := if p ≥ 15 then more o (p - 15) else o
  let o := b.copySlice a.toNat o o.size p.toNat (exact := false)
  if len == 0 then o else
  let o := (o.push far.toUInt8).push (far >>> 8).toUInt8
  if m ≥ 15 then more o (m - 15) else o
mutual
/-- Go on at `i`, with `w` for it; the plain bytes since `a` are not written yet. No copy begins in the last 12 bytes. -/
partial def go (b : @& ByteArray) (head back : Array Nat) (o : ByteArray) (a i : USize) (w : UInt64) : ByteArray :=
  if i + 12 ≥ b.usize then piece b o a b.usize 0 0 else
  let h := slot w
  let c := head[h]!.toUSize
  let r := if c == 0 then 0 else best b back i (i + (b.usize - i) / 8 * 8) c 4 0
  let head := head.set! h (i + 1).toNat
  let back := back.set! (i &&& 65535).toNat (far c i)
  let l := r &&& 0xFFFFFFFF
  if l ≥ 4 then through b head back (piece b o a i l ((i + 1 : USize) - (r >>> (32 : USize)))) (i + l) (i + 1) (next b w (i + 1))
  else go b head back o a (i + 1) (next b w (i + 1))
/-- Note the places up to `e`, the end of a copy, and go on there. -/
partial def through (b : @& ByteArray) (head back : Array Nat) (o : ByteArray) (e i : USize) (w : UInt64) : ByteArray :=
  if i ≥ e then go b head back o e e w else
  if i + 12 ≥ b.usize then through b head back o e (i + 1) (next b w (i + 1)) else
  let h := slot w
  let c := head[h]!.toUSize
  through b (head.set! h (i + 1).toNat) (back.set! (i &&& 65535).toNat (far c i)) o e (i + 1) (next b w (i + 1))
end
def pack (s : String) : ByteArray :=
  let b := s.toUTF8
  let o := nat8 (nat8 (ByteArray.emptyWithCapacity (b.size / 2 + 48)) b.size) s.length
  let o := go b (Array.replicate 16384 0) (Array.replicate (min 65536 b.size) 0) o 0 0 (first b 0)
  o.extract 0 o.size
/-- A number of 4 bits, that goes on from `i` if it is 15, and where the next byte is. -/
partial def number (b : @& ByteArray) (i n : USize) : USize × USize :=
  if n != 15 then (n, i) else rest i n
where
  rest (i n : USize) : USize × USize := let x := byte b i; if x == 255 then rest (i + 1) (n + 255) else (n + x.toUSize, i + 1)
/-- The last bytes again, `l` of them from `k` on. -/
partial def again (o : ByteArray) (k l : USize) : ByteArray := if l == 0 then o else let x := byte o k; again (o.push x) (k + 1) (l - 1)
partial def unpack (b : @& ByteArray) (i : USize) (o : ByteArray) : ByteArray :=
  let t := byte b i
  let (p, i) := number b (i + 1) (t >>> 4).toUSize
  let o := b.copySlice i.toNat o o.size p.toNat (exact := false)
  let i := i + p
  if i ≥ b.usize then o else
  let far := (byte b i).toUSize ||| (byte b (i + 1)).toUSize <<< 8
  let (l, i) := number b (i + 2) (t &&& 15).toUSize
  let l := l + 4
  let k := o.usize - far
  unpack b i (if l ≥ 48 && far ≥ l then let c := o.extract k.toNat (k + l).toNat; c.copySlice 0 o o.size l.toNat (exact := false) else again o k l)
end Pack
/-- Empty for a text of 2 GB. -/
@[noinline] def packText (s : @& String) : ByteArray := if s.utf8ByteSize ≥ 0x7fffffff then .empty else Pack.pack s
/-- The text that `packText` packed. -/
@[noinline] def unpackText (b : @& ByteArray) : String :=
  let n := (List.range 8).foldl (fun n i => n ||| (Pack.byte b i.toUSize).toNat <<< (8 * i)) 0
  (String.fromUTF8? (Pack.unpack b 16 (.emptyWithCapacity n))).getD ""
@[extern c inline "({ size_t n_ = lean_sarray_size(#1); (uint8_t)(n_ == lean_sarray_size(#2) && !__builtin_memcmp(lean_sarray_cptr(#1), lean_sarray_cptr(#2), n_)); })"]
private opaque samePackedPrim (a b : @& ByteArray) : Bool
@[noinline] def samePacked (a b : @& ByteArray) : Bool := samePackedPrim a b

end LeanPython.VM
