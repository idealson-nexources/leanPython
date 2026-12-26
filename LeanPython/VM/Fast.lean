-- Searches in text that are done byte by byte in C, for the paths that go through whole files
import LeanPython.VM.Ref
set_option autoImplicit false

namespace LeanPython.VM

@[extern c inline "(uint8_t)(__builtin_memchr(lean_string_cstr(#1), (int)#2, lean_string_size(#1) - 1) != 0)"]
private opaque hasBytePrim (s : @& String) (c : UInt8) : Bool
@[noinline] private def hasByte (s : @& String) (c : UInt8) : Bool := hasBytePrim s c
/-- Is the character `c` in `s`? -/
def hasChar (s : String) (c : Char) : Bool := if c.val < 128 then hasByte s c.val.toUInt8 else s.contains c

/-- False when no character of `s` is between U+C0000 and U+FFFFF. -/
def mayHaveSurr (s : String) : Bool := hasByte s 0xF3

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
size, 175 MB are packed in a second and 1 GB read. First 16 bytes: the size in bytes, the number of characters. Then, for each piece: a byte, the number of plain
bytes (4 bits) and the length of the copy less 4 (4 bits), 15 being continued in the bytes that follow; the plain bytes; the distance, 2 bytes. The last piece has no copy. -/
@[extern c inline "({ typedef struct { uint32_t head[16384]; uint16_t back[65536]; } W_; static W_ w_; extern void* malloc(size_t); extern void free(void*); \
  const uint8_t* s_ = (const uint8_t*)lean_string_cstr(#1); size_t n_ = lean_string_size(#1) - 1, i_ = 0, a_ = 0, q_ = 16, end_ = n_ > 12 ? n_ - 12 : 0; \
  uint8_t* o_ = n_ < 0x7fffffff ? (uint8_t*)malloc(n_ + n_ / 255 + 48) : 0; lean_object* r_; \
  if (!o_) r_ = lean_alloc_sarray(1, 0, 0); else { \
    uint64_t t_ = n_; __builtin_memcpy(o_, &t_, 8); t_ = lean_string_len(#1); __builtin_memcpy(o_ + 8, &t_, 8); __builtin_memset(w_.head, 255, sizeof w_.head); \
    for (;;) { size_t len_ = 0, at_ = 0; \
      while (i_ < end_) { uint64_t x_; __builtin_memcpy(&x_, s_ + i_, 8); uint32_t h_ = (uint32_t)(((x_ << 24) * 889523592379ull) >> 50), c_ = w_.head[h_], k_ = c_; \
        for (int d_ = 0; d_ < 4 && k_ != 0xffffffffu && i_ - k_ < 65536; d_++) { size_t l_ = 0; \
          while (i_ + l_ + 8 <= n_) { uint64_t u_, v_; __builtin_memcpy(&u_, s_ + k_ + l_, 8); __builtin_memcpy(&v_, s_ + i_ + l_, 8); if (u_ ^= v_) { l_ += __builtin_ctzll(u_) >> 3; break; } l_ += 8; } \
          if (l_ > len_) { len_ = l_; at_ = k_; } uint32_t b_ = w_.back[k_ & 65535]; if (!b_) break; k_ -= b_; } \
        w_.back[i_ & 65535] = c_ != 0xffffffffu && i_ - c_ < 65536 ? (uint16_t)(i_ - c_) : 0; w_.head[h_] = (uint32_t)i_; \
        if (len_ >= 4) break; len_ = 0; i_++; } \
      if (!len_) i_ = n_; \
      size_t p_ = i_ - a_, m_ = len_ ? len_ - 4 : 0; o_[q_++] = (uint8_t)((p_ < 15 ? p_ : 15) << 4 | (m_ < 15 ? m_ : 15)); \
      if (p_ >= 15) { size_t z_ = p_ - 15; for (; z_ >= 255; z_ -= 255) o_[q_++] = 255; o_[q_++] = (uint8_t)z_; } \
      __builtin_memcpy(o_ + q_, s_ + a_, p_); q_ += p_; if (!len_) break; \
      size_t g_ = i_ - at_; o_[q_++] = (uint8_t)g_; o_[q_++] = (uint8_t)(g_ >> 8); if (m_ >= 15) { size_t z_ = m_ - 15; for (; z_ >= 255; z_ -= 255) o_[q_++] = 255; o_[q_++] = (uint8_t)z_; } \
      a_ = i_ + len_; for (i_++; i_ < a_ && i_ < end_; i_++) { uint64_t x_; __builtin_memcpy(&x_, s_ + i_, 8); uint32_t h_ = (uint32_t)(((x_ << 24) * 889523592379ull) >> 50), c_ = w_.head[h_]; \
        w_.back[i_ & 65535] = c_ != 0xffffffffu && i_ - c_ < 65536 ? (uint16_t)(i_ - c_) : 0; w_.head[h_] = (uint32_t)i_; } i_ = a_; } \
    r_ = lean_alloc_sarray(1, q_, q_); __builtin_memcpy(lean_sarray_cptr(r_), o_, q_); free(o_); } r_; })"]
private opaque packPrim (s : @& String) : ByteArray
/-- Empty if there is no memory for it, or for a text of 2 GB. -/
@[noinline] def packText (s : @& String) : ByteArray := packPrim s
@[extern c inline "({ const uint8_t* s_ = lean_sarray_cptr(#1); const uint8_t* e_ = s_ + lean_sarray_size(#1); uint64_t n_, c_; __builtin_memcpy(&n_, s_, 8); __builtin_memcpy(&c_, s_ + 8, 8); s_ += 16; \
  lean_object* r_ = lean_alloc_string(n_ + 1, n_ + 1, c_); uint8_t* b_ = (uint8_t*)lean_string_cstr(r_); uint8_t* o_ = b_; \
  for (;;) { uint8_t t_ = *s_++; size_t p_ = t_ >> 4; if (p_ == 15) { uint8_t x_; do { x_ = *s_++; p_ += x_; } while (x_ == 255); } __builtin_memcpy(o_, s_, p_); o_ += p_; s_ += p_; if (s_ >= e_) break; \
    size_t g_ = s_[0] | (size_t)s_[1] << 8; s_ += 2; size_t l_ = (t_ & 15) + 4; if (l_ == 19) { uint8_t x_; do { x_ = *s_++; l_ += x_; } while (x_ == 255); } \
    if (g_ >= l_) { __builtin_memcpy(o_, o_ - g_, l_); o_ += l_; } else for (; l_; l_--, o_++) *o_ = o_[-(ptrdiff_t)g_]; } \
  *o_ = 0; r_; })"]
private opaque unpackPrim (b : @& ByteArray) : String
/-- The text that `packText` packed. -/
@[noinline] def unpackText (b : @& ByteArray) : String := unpackPrim b
@[extern c inline "({ size_t n_ = lean_sarray_size(#1); (uint8_t)(n_ == lean_sarray_size(#2) && !__builtin_memcmp(lean_sarray_cptr(#1), lean_sarray_cptr(#2), n_)); })"]
private opaque samePackedPrim (a b : @& ByteArray) : Bool
@[noinline] def samePacked (a b : @& ByteArray) : Bool := samePackedPrim a b

end LeanPython.VM
