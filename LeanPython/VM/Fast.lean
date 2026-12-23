-- Searches in text that are done byte by byte in C, for the paths that go through whole files
set_option autoImplicit false

namespace LeanPython.VM

@[extern c inline "(uint8_t)(__builtin_memchr(lean_string_cstr(#1), (int)#2, lean_string_size(#1) - 1) != 0)"]
private opaque hasBytePrim (s : @& String) (c : UInt8) : Bool
@[noinline] private def hasByte (s : @& String) (c : UInt8) : Bool := hasBytePrim s c
/-- Is the character `c` in `s`? -/
def hasChar (s : String) (c : Char) : Bool := if c.val < 128 then hasByte s c.val.toUInt8 else s.contains c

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
/-- `b`, `n` times. -/
def repBytes (b : ByteArray) (n : Int) : ByteArray := if n ≤ 0 || b.size == 0 then .empty else repU b n.toNat.toUSize
/-- `n` bytes `x`. -/
def repByte (n : Nat) (x : UInt8) : ByteArray := repU ⟨#[x]⟩ n.toUSize

end LeanPython.VM
