/- CPython's C API: objects shared with C code. The design is told in `README.md` beside this file.

For those who write exported functions:
* `toC v`: a new reference (`PyObject*`) to a value; `fromC p`: the value of a borrowed one; `takeC p`: the same for a reference that is given to us.
* `incRef`, `decRef`: count of a `PyObject*`; `typeC c`: borrowed `PyTypeObject*` of a class; `clsOf ty`: the class of a type.
* `api bad act`: body of an exported function that may run any code: an exception becomes the current one of the thread and `bad` the result.
  `obj act`: the same when the result is a new reference. `leaf`: without looking at the lists, for functions that touch no container.
* `callC f args`: calls a C function; `result r`: value of the new reference it returned, or its exception; `status r`: the same for an `int`.
* `lend c tag v`: borrowed reference to an item of the object `c`, which keeps it; `unlend c tag`: the item was replaced.
* `peek`, `poke`, `peek32`, `poke32`, `peek8`: memory; `cstr`: text at an address; `Off.ty.tp_flags`...: offsets of fields (`Data.lean`).
* An exported name may not begin with `_`: write `_PyX` as `PyLean_PyX` and end the file with `underscored name "_PyX _PyY"`.
* `int` parameters are `UInt32`: C leaves the other half of the register undefined.
* A block is made by `blockAlloc`, with its prefix; `sym? "PyX"` (`Ffi`) gives the address of an exported symbol. -/
import LeanPython.VM.Objects
import LeanPython.VM.Ffi
import LeanPython.VM.Lib.Thread
import LeanPython.VM.Lib.InitConfig
import LeanPython.VM.Capi.Data
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 sym?)

-- ============================================================
-- Memory
-- ============================================================

/-- `underscored n "_PyX _PyY"`: the symbols `_PyX`, `_PyY` lead to the functions exported as `PyLean_PyX`, `PyLean_PyY`. -/
macro "underscored " n:ident l:str : command => do
  let ns := (l.getString.splitOn " ").filter (!·.isEmpty)
  let one (x : String) := s!".ifndef {x}\\n.globl {x}\\n.type {x}, @function\\n{x}: jmp PyLean{x}@PLT\\n.endif\\n"
  -- numbers without `#`, which Lean would take for the number of an argument
  let oneMac (x : String) := s!".ifndef _{x}\\n.globl _{x}\\n.p2align 2\\n_{x}: b _PyLean{x}\\n.endif\\n"
  let code := Lean.Syntax.mkStrLit ("({\n%:ifdef __APPLE__\n__asm__(\".pushsection __TEXT,__text,regular,pure_instructions\\n" ++ String.join (ns.map oneMac) ++
    ".popsection\\n\");\n%:else\n__asm__(\".pushsection .text\\n" ++ String.join (ns.map one) ++ ".popsection\\n\");\n%:endif\nlean_box(0); })")
  let prim := Lean.mkIdentFrom n (n.getId.appendAfter "Prim")
  let c := Lean.mkIdent `c
  `(@[extern $c:ident inline $code:str] private opaque $prim (u : Unit) : BaseIO Unit
    @[noinline] private def $n : BaseIO Unit := $prim ()
    initialize $n:ident)

/-- `returnsStatus n "X Y"`: `X` and `Y` return a `PyStatus`. The functions exported as `PyLean_st_X` and `PyLean_st_Y` have its address as their first argument,
where x86-64 gives it; ARM64 gives it in a register of its own, and the arguments move by one. -/
macro "returnsStatus " n:ident l:str : command => do
  let ns := (l.getString.splitOn " ").filter (!·.isEmpty)
  let one (x : String) := s!".ifndef {x}\\n.globl {x}\\n.type {x}, @function\\n{x}: jmp PyLean_st_{x}@PLT\\n.endif\\n"
  let oneMac (x : String) := s!".ifndef _{x}\\n.globl _{x}\\n.p2align 2\\n_{x}: mov x5, x4\\nmov x4, x3\\nmov x3, x2\\nmov x2, x1\\nmov x1, x0\\nmov x0, x8\\nb _PyLean_st_{x}\\n.endif\\n"
  let code := Lean.Syntax.mkStrLit ("({\n%:ifdef __APPLE__\n__asm__(\".pushsection __TEXT,__text,regular,pure_instructions\\n" ++ String.join (ns.map oneMac) ++
    ".popsection\\n\");\n%:else\n__asm__(\".pushsection .text\\n" ++ String.join (ns.map one) ++ ".popsection\\n\");\n%:endif\nlean_box(0); })")
  let prim := Lean.mkIdentFrom n (n.getId.appendAfter "Prim")
  let c := Lean.mkIdent `c
  `(@[extern $c:ident inline $code:str] private opaque $prim (u : Unit) : BaseIO Unit
    @[noinline] private def $n : BaseIO Unit := $prim ()
    initialize $n:ident)
/- In `libpython` Lean starts when the interpreter does, and not when the library is loaded: only then is the seed of the hashes known, that `PyConfig` may hold. Until
then `lp_waiting` holds the address of what starts it; it is 0 in the program `leanPython`. A function that C may call before is one of these:
- it works on the memory of C alone, and touches no value that a module makes when it is initialized: no text, no list, no `Cell` (`tests/early.py` checks it);
- it keeps what was asked (`later`), which is done when Lean has started (`Embed.replay`);
- it starts Lean (`startsLean`), with the seed of the environment: a seed in `PyConfig` is then refused. -/
@[extern c inline "({ __asm__(\".ifndef lp_waiting\\n\"\n%:ifdef __APPLE__\n\".pushsection __DATA,__data\\n.p2align 3\\n.globl lp_waiting\\nlp_waiting: .quad 0\\n\"\n%:else\n\".pushsection .data\\n.balign 8\\n.globl lp_waiting\\n.type lp_waiting, @object\\n.size lp_waiting, 8\\nlp_waiting: .quad 0\\n\"\n%:endif\n\".popsection\\n.endif\\n\");
  extern size_t lp_waiting_ __asm__(\"lp_waiting\"); lp_waiting_ != 0; })"] private opaque waitingPrim (u : UInt8) : BaseIO Bool
/-- Has Lean not started yet? -/
@[noinline] def unstarted : BaseIO Bool := waitingPrim 0
@[extern c inline "({ extern size_t lp_waiting_ __asm__(\"lp_waiting\"); if (lp_waiting_) ((void (*)(void))lp_waiting_)(); lean_box(0); })"] private opaque startLeanPrim (u : UInt8) : BaseIO Unit
/-- Start it, if it has not. -/
@[noinline] def startLean : BaseIO Unit := startLeanPrim 0
/-- What was asked before the start, in order: a number for the function (0 reads the entry `i`), two arguments. -/
@[extern c inline "({ static size_t (*q_)[3]; static size_t n_; extern void* realloc(void*, size_t); size_t op_ = #1, r_ = 0; \
  if (op_) { q_ = realloc(q_, (n_ + 1) * sizeof *q_); if (!q_) lean_internal_panic_out_of_memory(); q_[n_][0] = op_; q_[n_][1] = #2; q_[n_][2] = #3; n_++; } \
  else if (#2 < n_) r_ = q_[#2][#3]; r_; })"] private opaque laterPrim (op a b : USize) : BaseIO USize
@[noinline] def later (op a : USize) (b : USize := 0) : BaseIO USize := laterPrim op a b

/-- `startsLean n "X Y"`: `X` and `Y`, exported as `PyLean_on_X` and `PyLean_on_Y`, start Lean first if it has not. -/
macro "startsLean " n:ident l:str : command => do
  let ns := (l.getString.splitOn " ").filter (!·.isEmpty)
  let one (x : String) := s!".ifndef {x}\\n.globl {x}\\n.type {x}, @function\\n{x}: movq lp_waiting@GOTPCREL(%rip), %r11\\nmovq (%r11), %r11\\ntestq %r11, %r11\\nje 1f\\n" ++
    "pushq %rdi\\npushq %rsi\\npushq %rdx\\npushq %rcx\\npushq %r8\\npushq %r9\\npushq %rax\\ncall *%r11\\npopq %rax\\npopq %r9\\npopq %r8\\npopq %rcx\\npopq %rdx\\npopq %rsi\\npopq %rdi\\n" ++
    s!"1: jmp PyLean_on_{x}@PLT\\n.endif\\n"
  let oneMac (x : String) := s!".ifndef _{x}\\n.globl _{x}\\n.p2align 2\\n_{x}: adrp x16, lp_waiting@GOTPAGE\\nldr x16, [x16, lp_waiting@GOTPAGEOFF]\\nldr x16, [x16]\\ncbz x16, 1f\\n" ++
    "stp x29, x30, [sp, -80]!\\nstp x0, x1, [sp, 16]\\nstp x2, x3, [sp, 32]\\nstp x4, x5, [sp, 48]\\nstp x6, x7, [sp, 64]\\nblr x16\\n" ++
    "ldp x0, x1, [sp, 16]\\nldp x2, x3, [sp, 32]\\nldp x4, x5, [sp, 48]\\nldp x6, x7, [sp, 64]\\nldp x29, x30, [sp], 80\\n" ++ s!"1: b _PyLean_on_{x}\\n.endif\\n"
  let code := Lean.Syntax.mkStrLit ("({\n%:ifdef __APPLE__\n__asm__(\".pushsection __TEXT,__text,regular,pure_instructions\\n" ++ String.join (ns.map oneMac) ++
    ".popsection\\n\");\n%:else\n__asm__(\".pushsection .text\\n" ++ String.join (ns.map one) ++ ".popsection\\n\");\n%:endif\nlean_box(0); })")
  let prim := Lean.mkIdentFrom n (n.getId.appendAfter "Prim")
  let c := Lean.mkIdent `c
  `(@[extern $c:ident inline $code:str] private opaque $prim (u : Unit) : BaseIO Unit
    @[noinline] private def $n : BaseIO Unit := $prim ()
    initialize $n:ident)
@[extern c inline "(\n%:ifdef __APPLE__\n((size_t*)#1)[#3]\n%:else\n#2\n%:endif\n)"] private opaque ofStructPrim (at_ onStack i : USize) : BaseIO USize
/-- A structure of more than 16 bytes given by value: on x86-64 it stands on the stack, where the arguments after the sixth are; ARM64 gives the address of a copy.
This is its word `i`, `onStack` on x86-64 and `at_` the first argument. -/
def ofStruct (at_ onStack : USize) (i : USize) : BaseIO USize := ofStructPrim at_ onStack i

@[extern c inline "(((size_t*)#1)[0]=#2, lean_box(0))"] opaque poke (p v : USize) : BaseIO Unit
@[extern c inline "((uint16_t*)#1)[0]"] opaque peek16 (p : USize) : BaseIO UInt16
@[extern c inline "(((uint16_t*)#1)[0]=#2, lean_box(0))"] opaque poke16 (p : USize) (v : UInt16) : BaseIO Unit
@[extern c inline "((double*)#1)[0]"] opaque peekF (p : USize) : BaseIO Float
@[extern c inline "(((double*)#1)[0]=#2, lean_box(0))"] opaque pokeF (p : USize) (v : Float) : BaseIO Unit
/-- Memory filled with zeros for what C code asks, 0 if there is none: whoever calls this says so. -/
-- glibc keeps small blocks for each thread, which `malloc` takes and `calloc` does not before 2.41: up to the size of these, `malloc` and zeros. Without the `asm`,
-- clang makes a `calloc` of the two again. The pages of a big block are zeros already: `calloc` knows it.
@[extern c inline "({ extern void *malloc(size_t), *calloc(size_t, size_t); size_t n_ = #1; void* p_;\n%:ifndef __APPLE__\nif (n_ <= 1032) { p_ = malloc(n_); __asm__(\"\" : \"+r\"(p_)); if (p_) __builtin_memset(p_, 0, n_); } else\n%:endif\np_ = calloc(1, n_); (size_t)p_; })"]
private opaque zeroedPrim (n : USize) : BaseIO USize
@[export lp_zeroed, noinline] def tryCalloc (n : USize) : BaseIO USize := zeroedPrim n
@[extern c inline "((size_t)mi_zalloc(#1))"] private opaque leanCalloc (n : USize) : BaseIO USize
@[extern c inline "(lean_internal_panic_out_of_memory(), lean_box(0))"] private opaque endedPrim (u : Unit) : BaseIO Unit
/-- Is there memory of Lean's allocator among what `cfree` gets? -/
@[extern c inline "({ static uint8_t s_; if (#1) __atomic_store_n(&s_, 1, __ATOMIC_RELAXED); __atomic_load_n(&s_, __ATOMIC_RELAXED); })"] private opaque straysPrim (found : UInt8) : BaseIO Bool
@[noinline] def strays (found : UInt8 := 0) : BaseIO Bool := straysPrim found
/-- For `calloc`, when `malloc` has no more: Lean's allocator may have free pages, and it alone gets what is kept aside for the time when the system refuses memory,
after which `MemoryError` is raised (`keepAside`). -/
@[export lp_calloc, noinline] def strayCalloc (n : USize) : BaseIO USize := do
  let p ← leanCalloc n
  if p == 0 then endedPrim ()
  discard <| strays 1
  return p
/-- Memory filled with zeros for what stands around the objects, where nothing can be raised: never 0. A function that takes a size from C code asks before
(`roomFor`, `newBlockC`, `callocC`). -/
def calloc (n : USize) : BaseIO USize := do
  let p ← tryCalloc n
  if p != 0 then return p else strayCalloc n
@[extern c inline "({ extern void free(void*); free((void*)#1); lean_box(0); })"] private opaque freePrim (p : USize) : BaseIO Unit
@[extern c inline "({ extern void free(void*); if (#1) { if (mi_is_in_heap_region((void*)#1)) mi_free((void*)#1); else free((void*)#1); } lean_box(0); })"]
private opaque strayFreePrim (p : USize) : BaseIO Unit
@[noinline] private def strayFree (p : USize) : BaseIO Unit := strayFreePrim p
def cfree (p : USize) : BaseIO Unit := do if ← strays then strayFree p else freePrim p
@[extern c inline "({ __builtin_memcpy((void*)#1, (void*)#2, #3); lean_box(0); })"] opaque memcpy (dst src n : USize) : BaseIO Unit
@[extern c inline "({ __builtin_memset((void*)#1, 0, #2); lean_box(0); })"] opaque zero (p n : USize) : BaseIO Unit
@[extern c inline "((uint8_t)(__builtin_memcmp((void*)#1, (void*)#2, #3) == 0))"] opaque memEq (a b n : USize) : BaseIO Bool
@[extern c inline "({ __builtin_memcpy((void*)#1, lean_sarray_cptr(#2), lean_sarray_size(#2)); lean_box(0); })"]
opaque putBytes (p : USize) (b : @& ByteArray) : BaseIO Unit
/-- The system may give this memory, about to be written, in pages of 2 MB: a copy then takes half the time, most of which went into taking pages.
An advice, for whole pages inside of the block only (`MADV_HUGEPAGE`): it changes no byte, and what it answers does not matter. `opaque`: nothing is to be proved from it. -/
@[extern c inline "({\n%:ifdef __linux__\nextern int madvise(void*, size_t, int); size_t a_ = (#1 + 0x1fffff) & ~(size_t)0x1fffff, z_ = (#1 + #2) & ~(size_t)0x1fffff; if (a_ < z_) madvise((void*)a_, z_ - a_, 14);\n%:endif\nlean_box(0); })"]
private opaque widePagesPrim (p n : USize) : BaseIO Unit
def widePages (p n : USize) : BaseIO Unit := if n ≥ 0x400000 then widePagesPrim p n else pure ()
@[extern c inline "({ size_t n_ = #2; lean_object* b_ = lean_alloc_sarray(1, n_, n_); __builtin_memcpy(lean_sarray_cptr(b_), (void*)#1, n_); b_; })"]
opaque getBytes (p n : USize) : BaseIO ByteArray
@[extern c inline "((size_t)__builtin_strlen((char*)#1))"] opaque strlen (p : USize) : BaseIO USize

/-- C string kept for ever. -/
def cdup (s : String) : BaseIO USize := do
  let b := s.toUTF8
  let p ← calloc (b.size + 1).toUSize
  putBytes p b
  return p
/-- Raise `MemoryError` for a size that no block can have: Lean stops the program when it cannot allocate. -/
def roomFor (n : USize) : M Unit := sizeOk n.toNat
def badCall {α : Type} : M α := raise "SystemError" "bad argument to internal function"
/-- Text at an address. -/
def cstr (p : USize) : BaseIO String := do
  if p == 0 then return ""
  return Ffi.fsDecode (← getBytes p (← strlen p))

@[extern c inline "((int64_t)(int32_t)#1 < 0)"] opaque neg32 (n : USize) : Bool

-- ============================================================
-- Lean objects held by C memory, as words
-- ============================================================

/-- Give a reference to memory: the word stands for it. -/
@[extern c inline "((size_t)#2)"] opaque ownPrim {α : Type} (a : α) : BaseIO USize
@[noinline] def ownV (v : Value) : BaseIO USize := ownPrim v
@[noinline] def ownU (u : U) : BaseIO USize := ownPrim u
-- a block that was given back has no tag and no fields: see `revive`
@[extern c inline "({ lean_object* o_ = (lean_object*)#3; if (__builtin_expect(!lean_is_scalar(o_) && !(*(size_t*)o_ >> 48), 0)) lean_internal_panic(\"a value was asked for after its end\"); lean_inc(o_); o_; })"] opaque getPrim {α : Type} [Nonempty α] (w : USize) : BaseIO α
@[extern c inline "((lean_object*)#3)"] private opaque takePrim {α : Type} [Nonempty α] (w : USize) : BaseIO α
/-- What a word stands for; the memory keeps its reference. -/
@[noinline] def getV (w : USize) : BaseIO Value := getPrim w
@[noinline] def getU (w : USize) : BaseIO U := getPrim w
@[noinline] def getArr (w : USize) : BaseIO (Array Value) := getPrim w
/-- Take back the reference that the memory had. -/
@[noinline] def takeV (w : USize) : BaseIO Value := takePrim w
@[noinline] def takeU (w : USize) : BaseIO U := takePrim w
/-- Forget the reference that the memory had. -/
@[extern c inline "({ lean_dec((lean_object*)#1); lean_box(0); })"] private opaque dropPrim (w : USize) : BaseIO Unit
@[noinline] def dropWord (w : USize) : BaseIO Unit := do if w != 0 then dropPrim w

@[extern c inline "((size_t)lean_ctor_get(#1, 0))"] private opaque field0 (v : @& Value) : BaseIO USize
@[extern c inline "((size_t)#1)"] private opaque ctorAddr (v : @& Value) : BaseIO USize

/-- Address that tells a value from others while it lives, as `Value.is` does; 0 for constants and for the integers of which there is one each. -/
@[noinline] def keyOf (v : @& Value) : BaseIO USize := do
  match v with
  | .str _ | .wide _ | .bytes _ | .tuple _ => field0 v
  -- an object and its `__dict__`, a module and its own, have the same cell
  | .module r => return r.raw + 2
  | .obj _ r _ => return r.raw + 4
  | .list r | .dict r | .set r | .fset r | .bytearray r | .mview r | .cls r | .func r | .bi _ _ r | .cell r | .iter _ r | .gen _ r
  | .prop r | .staticm r | .classm r | .exc r | .weak r | .desc _ r | .opq r => return r.raw
  | .unbound | .dummy | .none | .bool _ | .ellipsis | .notImpl => return 0
  | .int n => if oneInt n then return 0 else ctorAddr v
  | v => ctorAddr v

/-- `a && (← b)` runs `b` first whatever `a` is. This runs it only if `a` holds, for what may not be read otherwise (`tests/reads.py`). -/
@[inline] def andAlso (a : Bool) (b : BaseIO Bool) : BaseIO Bool := if a then b else pure false

/-- Tables from words to words: 0 mirrors by the key of their value, 1 `CRef` by the address of their object.
2 keys of the mirrors by their address, once asked for (`isMirror`).
Operations: 0 look up, 1 set, which gives the word that was there, 2 remove (only if the word is `v`, when that is not 0), 3 first place from there on whose key is that of an object (`ofObject`), 4 number of
places, 5 key and 6 word of a place, 7 how many there are, 8 the first of `v` cells, whose addresses stand at `k`, that belongs to an object of the table
 or that has a node (see `keyOf`, `nodesOf`), or `v`; 9 before, for `v` cells in all: bits by the
 addresses in the table, which spare most of the looks at it when it is small beside them; 10 forgets the bits.
 A table gets twice the room when half of it is used, and half of it when an eighth is; without memory for the new one it stays, as long as a place is free, and
 what is kept aside is given back (`lowMemory`) once a quarter is. Its memory comes from the system and goes back there: `malloc` keeps at its
end, for good, twice as much as the longest block that was ever freed, which is 64 MB after a table of some hundred thousand objects. The smallest table has 16 KB,
a page of macOS. -/
@[extern c inline "({ static size_t* tab_[3]; static size_t cap_[3], num_[3]; extern void* mmap(void*, size_t, int, int, int, long); extern int munmap(void*, size_t); \
  uint32_t w_ = #1, op_ = #2; size_t k_ = #3, x_ = #4, r_ = 0; \
  if (op_ == 1 ? (num_[w_] + 1) * 2 > cap_[w_] : op_ == 2 && num_[w_] * 8 < cap_[w_] && cap_[w_] > 4096) { \
    size_t oc_ = cap_[w_], nc_ = op_ == 2 ? oc_ / 2 : oc_ ? oc_ * 2 : 1024; size_t* ot_ = tab_[w_]; size_t* nt_ = (size_t*)mmap(0, nc_ * 16, 3, \n%:ifdef __APPLE__\n0x1002\n%:else\n0x22\n%:endif\n, -1, 0); \
    if (nt_ == (size_t*)-1 && num_[w_] * 4 > oc_ * 3) { extern lean_object* lp_low_memory(uint8_t, uint64_t, size_t); lp_low_memory(1, 0, 0); nt_ = (size_t*)mmap(0, nc_ * 16, 3, \n%:ifdef __APPLE__\n0x1002\n%:else\n0x22\n%:endif\n, -1, 0); } \
    if (nt_ == (size_t*)-1) { if (num_[w_] + 1 >= oc_) lean_internal_panic_out_of_memory(); } else { \
    for (size_t i_ = 0; i_ < oc_; i_++) if (ot_[2 * i_]) { size_t j_ = (size_t)((ot_[2 * i_] * 0x9E3779B97F4A7C15ULL) >> 32) & (nc_ - 1); \
      while (nt_[2 * j_]) j_ = (j_ + 1) & (nc_ - 1); nt_[2 * j_] = ot_[2 * i_]; nt_[2 * j_ + 1] = ot_[2 * i_ + 1]; } \
    if (oc_) munmap(ot_, oc_ * 16); tab_[w_] = nt_; cap_[w_] = nc_; } } \
  static uint64_t* bit_; static int low_; extern void *calloc(size_t, size_t), free(void*); \
  if (op_ == 9) { if (num_[w_] && cap_[w_] < 4 * x_) { low_ = 52; while (low_ > 40 && (size_t)1 << (64 - low_) < 16 * num_[w_]) low_--; bit_ = (uint64_t*)calloc(((size_t)1 << (64 - low_)) / 64, 8); \
    if (bit_) for (size_t i_ = 0; i_ < cap_[w_]; i_++) { size_t y_ = tab_[w_][2 * i_]; if (y_) { y_ = ((y_ >> 3) * 0x9E3779B97F4A7C15ULL) >> low_; bit_[y_ / 64] |= (uint64_t)1 << (y_ % 64); } } } } \
  else if (op_ == 10) { free(bit_); bit_ = 0; } \
  else if (op_ == 8) { size_t* t_ = tab_[w_]; size_t m_ = cap_[w_] - 1, *c_ = (size_t*)k_; if (!num_[w_]) r_ = x_; else for (; r_ < x_; r_++) { size_t d_ = 0; \
    if (bit_) { size_t y_ = ((c_[r_] >> 3) * 0x9E3779B97F4A7C15ULL) >> low_; if (!(bit_[y_ / 64] >> (y_ % 64) & 1)) continue; } \
    for (; d_ < 5; d_ += 1 + !d_) { size_t y_ = c_[r_] + d_, i_ = (size_t)((y_ * 0x9E3779B97F4A7C15ULL) >> 32) & m_; while (t_[2 * i_] && t_[2 * i_] != y_) i_ = (i_ + 1) & m_; if (t_[2 * i_]) break; } \
    if (d_ < 5) break; } } \
  else if (op_ == 3) for (r_ = k_; r_ < cap_[w_] && (!tab_[w_][2 * r_] || tab_[w_][2 * r_] & 1); r_++); else if (op_ == 4) r_ = cap_[w_]; else if (op_ == 7) r_ = num_[w_]; else if (op_ >= 5) r_ = tab_[w_][2 * k_ + op_ - 5]; \
  else if (cap_[w_]) { size_t* t_ = tab_[w_]; size_t m_ = cap_[w_] - 1, i_ = (size_t)((k_ * 0x9E3779B97F4A7C15ULL) >> 32) & m_; \
    while (t_[2 * i_] && t_[2 * i_] != k_) i_ = (i_ + 1) & m_; \
    if (op_ == 0) r_ = t_[2 * i_] ? t_[2 * i_ + 1] : 0; \
    else if (op_ == 1) { if (t_[2 * i_]) r_ = t_[2 * i_ + 1]; else num_[w_]++; t_[2 * i_] = k_; t_[2 * i_ + 1] = x_; } \
    else if (t_[2 * i_] && (!x_ || t_[2 * i_ + 1] == x_)) { num_[w_]--; size_t hole_ = i_, j_ = i_; \
      for (;;) { j_ = (j_ + 1) & m_; if (!t_[2 * j_]) break; size_t h_ = (size_t)((t_[2 * j_] * 0x9E3779B97F4A7C15ULL) >> 32) & m_; \
        if (((j_ - h_) & m_) >= ((j_ - hole_) & m_)) { t_[2 * hole_] = t_[2 * j_]; t_[2 * hole_ + 1] = t_[2 * j_ + 1]; hole_ = j_; } } \
      t_[2 * hole_] = 0; } } \
  r_; })"]
private opaque tablePrim (which op : UInt32) (k v : USize) : BaseIO USize
-- in one place only: the tables are static variables of this expression
@[noinline] def tableOp (which op : UInt32) (k v : USize) : BaseIO USize := tablePrim which op k v
/-- Is table 2 kept? -/
initialize backOn : Cell Bool ← mkCell false
/-- Keys of objects are multiples of 8, or 2 or 4 more; those of nodes are odd. -/
@[inline] def ofObject (k : USize) : Bool := k != 0 && k &&& 1 == 0
@[noinline] def table (which op : UInt32) (k v : USize) : BaseIO USize := do
  if which == 0 && (op == 1 || op == 2) then if ofObject k then if ← backOn.get then
    let old ← tableOp 0 0 k 0
    if op == 2 && v != 0 && old != v then return 0
    if old != 0 then discard <| tableOp 2 2 old 0
    if op == 1 then discard <| tableOp 2 1 v k
  tableOp which op k v
/-- Mirrors of the table, with their keys. -/
def tableAll : BaseIO (Array (USize × USize)) := do
  let n ← tableOp 0 4 0 0
  let mut out := #[]
  let mut i ← tableOp 0 3 0 0
  while i < n do
    out := out.push (← tableOp 0 5 i 0, ← tableOp 0 6 i 0)
    i ← tableOp 0 3 (i + 1) 0
  return out
/-- Is there a mirror at this address, which may be any number? -/
def isMirror (n : USize) : BaseIO Bool := do
  if !(← backOn.get) then
    backOn.set true
    for (k, p) in ← tableAll do discard <| tableOp 2 1 p k
  return (← tableOp 2 0 n 0) != 0
/-- Mirror of the value with this key, which may sleep, or 0. -/
def mirrorAt (key : USize) : BaseIO USize := table 0 0 key 0

-- ============================================================
-- Blocks
-- ============================================================

def prefixSize : USize := 48
/-- Lean word: the value of a mirror, the payload of an instance of a C type. -/
def wordAt (p : USize) : USize := p - 32
/-- Key of a mirror in the table. -/
def keyAt (p : USize) : USize := p - 24
/-- Work word of the collector. -/
def workAt (p : USize) : USize := p - 16
/-- Mirrors: what goes with them (`Extra`); instances of C types: their attributes. -/
def extraAt (p : USize) : USize := p - 8

/-- Can no machine hold a block of so many bytes? -/
def hugeSize (n : USize) : Bool := n > 0x7FFFFFFFFFFF
/-- Fresh block filled with zeros, after its prefix; 0 if there is no memory. It has room for `ob_type`, see `blockFree`. -/
def blockAlloc (size : USize) : BaseIO USize := do
  let p ← tryCalloc ((if size < 16 then 16 else size) + prefixSize)
  return if p == 0 then 0 else p + prefixSize
/-- The same for the interpreter itself, never 0. -/
def blockOwn (size : USize) : BaseIO USize := return (← calloc ((if size < 16 then 16 else size) + prefixSize)) + prefixSize
/-- Number of freed blocks that a list was seen to hold, one more if `more`: what takes their place in memory looks the same in the list. -/
@[extern c inline "({ static size_t k_; k_ += #1; k_; })"] private opaque heldFreedPrim (more : UInt8) : BaseIO USize
@[noinline] def heldFreed (more : UInt8 := 0) : BaseIO USize := heldFreedPrim more
/-- In the block of a mirror that a list was seen to hold: the cell of the last such list. The word serves another purpose in objects that are not mirrors. -/
def heldAt (p : USize) : USize := p - 48
/-- `dropWord` for the reference that may be the last one: what the value holds ends in the order of CPython. Not while the collector works: it has emptied
cells, which `letEnd` would read. -/
@[noinline] def endWord (w : USize) : BaseIO Unit := do
  if w == 0 then return
  if ← orderly then if !(← collecting.get) then return ← letEnd (← takeV w)
  dropWord w
/-- Free a block, with the Lean word and the attributes that it has. What is freed is in no table: C code ends blocks by itself (`PyObject_Free` in the
`tp_dealloc` of a type of C), and one of them may stand for a value of Lean, as those of the capsules that Lean made do. -/
def blockFree (p : USize) : BaseIO Unit := do
  if p != 0 then
    let key ← peek (keyAt p)
    if key != 0 then if (← mirrorAt key) == p then discard <| table 0 2 key 0
    if (← peek (heldAt p)) != 0 then discard <| heldFreed 1
    let w ← peek (wordAt p)
    let x ← peek (extraAt p)
    -- its type, as `_PyObject_IsFreed` expects it of the debug allocator
    poke (p + 8) 0xDDDDDDDDDDDDDDDD
    cfree (p - prefixSize)
    -- the attributes are in the value too, which must be alone to end in the order of CPython (`Release.lean`)
    dropWord x
    endWord w

def immortal : USize := 0xFFFFFFFF
def sleepBit : USize := (1 : USize) <<< 61
initialize numAsleep : Cell Nat ← mkCell 0
/-- How many were left by the last `sweepSleepers`. -/
initialize sweptAt : Cell Nat ← mkCell 0
/-- Sleeping blocks from which on those of ended objects are looked for. -/
initialize sleepLimit : Cell Nat ← mkCell 20000
@[extern c inline "({ \n%:ifdef __APPLE__\n%:define malloc_usable_size malloc_size\n%:endif\nextern size_t malloc_usable_size(void*); void* p_ = (void*)(#1 - 48); (#2 && mi_is_in_heap_region(p_) ? mi_usable_size(p_) : malloc_usable_size(p_)) - 48; })"] private opaque roomPrim (p : USize) (strays : Bool) : BaseIO USize
/-- Bytes that a block has. -/
@[noinline] def roomOf (p : USize) : BaseIO USize := do roomPrim p (← strays)
@[extern c inline "(__builtin_memset((void*)(#1 + 16), 0, #2 - 16), lean_box(0))"] private opaque wipePrim (p size : USize) : BaseIO Unit
@[noinline] def wipe (p size : USize) : BaseIO Unit := wipePrim p size
/-- `ob_type` -/
@[inline] def tyOf (p : USize) : BaseIO USize := peek (p + 8)
@[inline] def flagsOf (ty : USize) : BaseIO USize := peek (ty + Off.ty.tp_flags)
def incRef (p : USize) : BaseIO Unit := do
  let n ← peek p
  if !neg32 n then poke p (n + 1)

/-- Bits of `tp_flags` of our own, never inherited: the instances are mirrors; they have a payload, their attributes, in the prefix. -/
def fMirror : USize := (1 : USize) <<< 40
def fPayload : USize := (1 : USize) <<< 41
def fAttrs : USize := (1 : USize) <<< 42
/-- Of the type of a class written in Python: it is counted, and ends with the class. Those of other classes stay for ever. -/
def fOurs : USize := (1 : USize) <<< 43
def fHeap : USize := (1 : USize) <<< 9
def fInt : USize := (1 : USize) <<< 24
def fList : USize := (1 : USize) <<< 25
def fTuple : USize := (1 : USize) <<< 26
def fBytes : USize := (1 : USize) <<< 27
def fStr : USize := (1 : USize) <<< 28
def fDict : USize := (1 : USize) <<< 29
def fExc : USize := (1 : USize) <<< 30
def fType : USize := (1 : USize) <<< 31
/-- Does this mirror sleep? The block of an object that has a cell stays where it is when C gives its last reference back and Lean still has the object:
C code relies on addresses that do not change. It holds nothing but its type then, has a reference count of one, and wakes up when C gets the object
again (`mirror`) or uses an address that it kept (`rouse`). The word is 0, or this bit and the kind of value (`sleepKind`).
A type never sleeps, and one that C code made (a static one, or in memory of its own as those of numpy) has no words of ours before it: what is read there is the end
of something else, any number. -/
def asleep (p : USize) : BaseIO Bool := do
  if (← peek (workAt p)) &&& sleepBit == 0 then return false
  let ty ← tyOf p
  -- a type that is not ready may have none
  if ty == 0 then return false
  return (← flagsOf ty) &&& fType == 0
initialize hasBlock.set fun r => (· != 0) <$> mirrorAt r
/-- Mirror of the value with this key, or 0 if C has no reference to it. -/
def mirrorGet (key : USize) : BaseIO USize := do
  let p ← mirrorAt key
  if p == 0 then return 0
  return if ← asleep p then 0 else p

-- Calls of C functions, with as many arguments as they are given (at most 8).
@[extern c inline "((size_t(*)(size_t,size_t,size_t,size_t,size_t,size_t,size_t,size_t))#1)(#2,#3,#4,#5,#6,#7,#8,#9)"]
private opaque callPrim (f a b c d e g h i : USize) : BaseIO USize
/-- `errno`, which functions called between a system call and the reading of its error must keep. -/
@[extern c inline "({\n%:ifdef __APPLE__\n%:define __errno_location __error\n%:endif\n extern int* __errno_location(void); if (#1) *__errno_location() = (int)#2; (size_t)*__errno_location(); })"] private opaque errnoPrim (set : UInt8) (v : USize) : BaseIO USize
@[noinline] def errnoGet : BaseIO USize := errnoPrim 0 0
@[noinline] def errnoPut (v : USize) : BaseIO Unit := discard <| errnoPrim 1 v
/-- Call without any preparation: the function must not look at Python objects that Lean may have changed. -/
@[noinline] def callRaw (f : USize) (a b c d e g h i : USize := 0) : BaseIO USize := callPrim f a b c d e g h i

/-- One more than the size of `pool` when the running call of C began, 0 outside of C. -/
initialize poolLevel : Cell Nat ← mkCell 0
/-- Release of an object of a C type outside of a call of C. -/
initialize deallocHook : Cell (USize → BaseIO Unit) ← mkCell fun _ => pure ()
/-- Call `tp_dealloc`. -/
def dealloc (p : USize) : BaseIO Unit := do
  let ty ← tyOf p
  if (← poolLevel.get) == 0 then if (← flagsOf ty) &&& fMirror == 0 then return ← (← deallocHook.get) p
  discard <| callRaw (← peek (ty + Off.ty.tp_dealloc)) p
def decRef (p : USize) : BaseIO Unit := do
  let n ← peek p
  if !neg32 n then
    poke p (n - 1)
    if n == 1 then dealloc p
def decRef? (p : USize) : BaseIO Unit := do if p != 0 then decRef p
/-- `decRef?` for `n` references that stand one after the other, from the last to the first, as `tupledealloc` and `list_dealloc` do. -/
@[noinline] def dropItems (at_ : USize) : Nat → BaseIO Unit
  | 0 => pure ()
  | n + 1 => do
    decRef? (← peek (at_ + 8 * n.toUSize))
    dropItems at_ n

/-- Address of an exported symbol, which must exist. -/
def symAddr (n : String) : BaseIO USize := return (← sym? n).getD 0

-- ============================================================
-- References that Lean values own on objects of C types
-- ============================================================

/-- An object of C waits for the next safe point to be given back: `d`, 16 bytes, holds its address, then the next block of the chain. No memory is taken here: many
may end at once, when a program is at the end of it. -/
def noteDead (d : USize) : BaseIO Unit := do
  poke (d + 8) 0
  if (← deadRefs.get) == 0 then deadRefs.set d else poke ((← lastDead.get) + 8) d
  lastDead.set d
  refsWait
/-- Take those that are `gone` out of the chain, and free their blocks; how many there were. -/
def dropDead (gone : USize → Bool) : BaseIO USize := do
  let mut n : USize := 0
  let mut before : USize := 0
  let mut d ← deadRefs.get
  while d != 0 do
    let next ← peek (d + 8)
    if gone (← peek d) then
      if before == 0 then deadRefs.set next else poke (before + 8) next
      if next == 0 then lastDead.set before
      cfree d
      n := n + 1
    else before := d
    d := next
  return n
/-- Release of a `CRef`. C code does not run here, in the middle of anything: the last reference waits for the next safe point. -/
@[export PyLean_ref_free] def refFree (d : USize) : BaseIO Unit := do
  let p ← peek d
  discard <| table 1 2 p 0
  let n ← peek p
  let attrs ← peek (d + 8)
  if neg32 n || n > 1 then
    if !neg32 n then poke p (n - 1)
    cfree d
  else noteDead d
  dropWord attrs
@[extern c inline "({ extern lean_object* PyLean_ref_free(size_t); extern lean_object* lp_guard_scan(size_t, lean_object*); static lean_external_class* g_ = 0; if (!g_) g_ = lean_register_external_class((void(*)(void*))PyLean_ref_free, (void(*)(void*, b_lean_obj_arg))lp_guard_scan); lean_alloc_external(g_, (void*)#1); })"]
private opaque refPrim (d : USize) : BaseIO Guard
/-- `CRef`: owns one reference to the object at `p`, and the attributes of its proxies. -/
@[noinline] def mkRef (p : USize) (attrs : U) : BaseIO Guard := do
  let d ← calloc 16
  poke d p
  poke (d + 8) (← ownU attrs)
  let g ← refPrim d
  discard <| table 1 1 p g.addr
  return g
@[extern c inline "({ extern lean_object* PyLean_ref_free(size_t); lean_external_object* x_ = lean_to_external(#1); x_->m_class->m_finalize == (void(*)(void*))PyLean_ref_free ? (size_t)x_->m_data : 0; })"]
private opaque refData (g : @& Guard) : BaseIO USize
/-- Address of the C object that a value stands for, or 0. -/
def nativeOf (v : @& Value) : BaseIO USize := do
  match v with
  | .obj _ _ (.owned g _) => let d ← refData g; if d == 0 then return 0 else peek d
  | _ => return 0


-- ============================================================
-- The thread's state and its exception
-- ============================================================

/-- `PyThreadState*` of the running thread. -/
initialize tstate : Cell USize ← mkCell 0
/-- Room for the state of an interpreter, all zeros: more than a `PyInterpreterState` (`interpSize` on Linux). We read nothing in it, but CPython's
`Python-ast.c`, compiled into a module, keeps its classes in the field `ast`. -/
def interpRoom : USize := 0x80000
initialize started : Cell Bool ← mkCell false
/-- Set while the items of a long list are given to C. -/
initialize crowd : Cell Bool ← mkCell false
/-- Installs the checks of `PYTHONMALLOC=debug`. -/
initialize debugAlloc : Cell (BaseIO Unit) ← mkCell (pure ())

/-- Shapes of the blocks of mirrors that have something to keep beside their fields. -/
structure Extra where
  /-- Items lent to C, by tag. -/
  lent : Std.HashMap UInt64 USize := {}
  /-- Items that another one replaced, which C may still look at: the latest ones. -/
  old : Array USize := #[]
  /-- Memory to free. -/
  mem : Array USize := #[]
instance : Inhabited Extra := ⟨{}⟩
/-- CPython's `_PyRuntime`: code compiled with its internal headers finds constant objects there (`_Py_ID`, `_Py_STR`, `_PyLong_GetZero`…). No prefix can
stand before them: they have the address of their value nowhere. -/
@[extern c inline "({ extern char _PyRuntime[]; (size_t)_PyRuntime; })"] opaque runtimeP (u : Unit) : USize
def inRuntime (p : USize) : Bool := p - runtimeP () < rtSize

-- Objects of built-in types whose memory did not come from `PyObject_Malloc`: static ones, and those that `PyObject_Init` made in a block of `malloc`. The words
-- before them belong to somebody else, and are neither read nor written.
/-- What is known of such an object. -/
structure Guest where
  ty : USize
  /-- Its value, as `ownV` gives it, 0 before the first look. -/
  word : USize := 0
  /-- What goes with it, as for other blocks (`Extra`). -/
  extra : U
  /-- In the data of a library, where nothing else takes its place. -/
  fixed : Bool
/-- By address. Invariant: an entry is of the object that is there now. A library is never unloaded; what stands in a block of `malloc` was made immortal, so that
nothing here frees it: when the count or the type is another one, C code gave the block back, and `guestAt` drops the entry. -/
initialize guests : Cell (Std.HashMap USize Guest) ← mkCell {}
/-- Must this address be looked at more closely, because of `_PyRuntime` or of `guests`? One comparison, with a size that is that of `_PyRuntime` as long as there is no guest, then as
large as can be: a false yes costs time and nothing else. -/
@[extern c inline "({ extern char _PyRuntime[]; extern size_t _PyLean_apart; (uint8_t)__builtin_expect((size_t)#1 - (size_t)_PyRuntime < _PyLean_apart, 0); })"] private opaque apartPrim (p : USize) : BaseIO Bool
@[inline] def apart (p : USize) : BaseIO Bool := apartPrim p
@[extern c inline "({ extern size_t _PyLean_apart; _PyLean_apart = #1; lean_box(0); })"] private opaque setApart (n : USize) : BaseIO Unit
initialize setApart rtSize
@[noinline] def guestAt (p : USize) : BaseIO (Option Guest) := do
  let some g := (← guests.get)[p]? | return none
  if !g.fixed then if (← peek (p + 8)) != g.ty || !neg32 (← peek p) then
    guests.modify (·.erase p)
    dropWord g.word
    return none
  return some g
/-- Is it an object without a prefix? -/
def isGuest (p : USize) : BaseIO Bool := do if ← apart p then return (← guestAt p).isSome else return false
def newGuest (p ty : USize) (fixed : Bool) : BaseIO Unit := do
  if let some g := (← guests.get)[p]? then dropWord g.word
  let extra ← mkU ({} : Extra)
  guests.modify (·.insert p { ty, extra, fixed })
  setApart (0 - 1)

def extraOf (p : USize) : BaseIO (Cell Extra) := do
  if ← apart p then if let some g ← guestAt p then return g.extra.ref Extra
  let w ← peek (extraAt p)
  if w != 0 then return (← getU w).ref Extra
  let u ← mkU ({} : Extra)
  poke (extraAt p) (← ownU u)
  return u.ref Extra
/-- Memory that lives as long as the mirror. -/
def keepMem (p mem : USize) : BaseIO Unit := do (← extraOf p).modify fun e => { e with mem := e.mem.push mem }

-- Containers that both sides read. Each has a node of 14 words:
--  0, 1  next and previous bytearray
--  2     the object
--  3     list: Array last seen, held, so that Lean's changes make another one
--  4, 5, 6  list: copy of `ob_item`, its size, room of the copy; dict or set: 6 is the offset of its size; bytearray: 5 is the size that C was shown,
--           6 is 1 while `pinSync` looks after its place
--  7, 8  cell of the value; kind: 0 list, 1 dict or set of an instance of a subclass, 2 bytearray
--  9     next node of the same cell
--  10, 11  next and previous list that was compared since C ran last (`ringSeen`)
--  12, 13  next and previous container that Lean changed (`ringDirty`)
--  14    list: `heldFreed` when it was last found to be the same
-- A crossing costs nothing for a container that nobody uses. C writes into lists without telling: the cell of a list that C may have changed is
-- marked (1), and the list is compared when Lean reads it; before that if C gave back an item, whose end must not wait (`lookSoon`). Lean's changes of a marked cell (2) put its nodes among the dirty ones, which are
-- written before C runs. The block of a dict or a set itself needs no node: the address of its cell finds it, and there is only a number to write
-- (`sizesNode`). The bytes of bytearrays may come to be shared by a mere read: they are all looked at each time.
/-- Mark or unmark a cell. -/
@[extern c inline "({ lean_object* r_ = (lean_object*)#1; if (__builtin_expect(!lean_is_ref(r_), 0)) lean_internal_panic(\"a cell was marked after its end\"); \
  r_->m_other = (r_->m_other | #2) & ~#3; lean_box(0); })"] private opaque markPrim (r : USize) (on off : UInt32) : BaseIO Unit
@[noinline] def markCell (r : USize) (on off : UInt32) : BaseIO Unit := markPrim r on off
/-- Rings of nodes, by the place of their links in the node: 0 put `n` at the end, 1 take it out, 2 take the first one out, 3 is the ring empty?,
4 where the ring begins, for `calmIn` and `calmOut`: it is empty when the word `at_` there leads back there. -/
@[extern c inline "({ static size_t head_[2][14]; size_t* n_ = (size_t*)#3; size_t a_ = #1; size_t* h_ = head_[a_ == 12]; if (!h_[a_]) h_[a_] = h_[a_ + 1] = (size_t)h_; size_t r_ = 0; \
  if (#2 == 0) { if (!n_[a_]) { size_t* l_ = (size_t*)h_[a_ + 1]; l_[a_] = (size_t)n_; n_[a_ + 1] = (size_t)l_; n_[a_] = (size_t)h_; h_[a_ + 1] = (size_t)n_; } } \
  else if (#2 == 3) r_ = (size_t*)h_[a_] == h_; else if (#2 == 4) r_ = (size_t)h_; \
  else { if (#2 == 2) n_ = (size_t*)h_[a_] == h_ ? 0 : (size_t*)h_[a_]; if (n_ && n_[a_]) { ((size_t*)n_[a_ + 1])[a_] = n_[a_]; ((size_t*)n_[a_])[a_ + 1] = n_[a_ + 1]; n_[a_] = n_[a_ + 1] = 0; } r_ = (size_t)n_; } r_; })"]
private opaque ringPrim (at_ : USize) (op : UInt32) (n : USize) : BaseIO USize
@[noinline] def ringOp (at_ : USize) (op : UInt32) (n : USize) : BaseIO USize := ringPrim at_ op n
def ringSeen : USize := 10
def ringDirty : USize := 12
@[extern c inline "({ extern char PyLong_Type[]; (size_t)PyLong_Type; })"] private opaque intTyC : BaseIO USize
@[extern c inline "({ extern char PyFloat_Type[]; (size_t)PyFloat_Type; })"] private opaque floatTyC : BaseIO USize
/-- First item of a list, from `i` on and before `j`, that is not the one that was seen, or `j`. A block at the same place may be another one, made after
the end of the first: its value must be the one of the Array, a word that Lean knows, or a number. -/
@[extern c inline "({ size_t* n_ = (size_t*)#1; size_t i_ = #2, j_ = #3; size_t** its_ = (size_t**)((size_t*)n_[2])[3]; size_t* s_ = (size_t*)n_[4]; lean_object* a_ = (lean_object*)n_[3]; \
  for (; i_ < j_; i_++) { size_t* q_ = its_[i_]; if ((size_t)q_ != s_[i_]) break; \
    if (!q_ || (int32_t)q_[0] < 0 || !(((size_t*)q_[1])[21] >> 40 & 1)) continue; \
    if (!a_ || i_ >= lean_array_size(a_)) break; \
    lean_object* v_ = lean_array_get_core(a_, i_); lean_object* w_ = (lean_object*)q_[-4]; if (v_ == w_) continue; if (lean_is_scalar(v_)) break; \
    if (w_) { if (lean_is_scalar(w_) || lean_ptr_tag(w_) != lean_ptr_tag(v_)) break; unsigned c_ = lean_ctor_num_objs(v_), k_ = 0; \
      while (k_ < c_ && lean_ctor_get(v_, k_) == lean_ctor_get(w_, k_)) k_++; if (!c_ || k_ < c_) break; } \
    else if (q_[1] == #4 && lean_ptr_tag(v_) == 4) { lean_object* x_ = lean_ctor_get(v_, 0); size_t t_ = q_[2]; uint32_t* d_ = (uint32_t*)(q_ + 3); if (!lean_is_scalar(x_) || t_ >> 3 > 2) break; \
      int64_t m_ = (t_ >> 3 ? (int64_t)d_[0] : 0) | (t_ >> 3 > 1 ? (int64_t)d_[1] << 30 : 0); if ((t_ & 3) == 2) m_ = -m_; if (m_ != lean_scalar_to_int64(x_)) break; } \
    else if (q_[1] == #5 && lean_ptr_tag(v_) == 5) { double f_ = lean_ctor_get_float(v_, 0); if (__builtin_memcmp(&f_, q_ + 2, 8)) break; } \
    else break; } i_; })"]
private opaque sameItemsPrim (n i j intT floatT : USize) : BaseIO USize
@[noinline] def sameItems (n i j : USize) : BaseIO USize := do sameItemsPrim n i j (← intTyC) (← floatTyC)
/-- Did C change this list since it was seen? -/
@[extern c inline "({ size_t* n_ = (size_t*)#1; size_t* p_ = (size_t*)n_[2]; (uint8_t)(p_[2] != n_[5] || (p_[2] && __builtin_memcmp((void*)p_[3], (void*)n_[4], p_[2] * 8))); })"]
private opaque listChangedPrim (n : USize) : BaseIO Bool
@[noinline] def listChanged (n : USize) : BaseIO Bool := do
  if ← listChangedPrim n then return true
  let k ← heldFreed
  if (← peek (n + 112)) == k then return false
  let size ← peek (n + 40)
  if (← sameItems n 0 size) < size then return true
  poke (n + 112) k
  return false
/-- Note the mirrors among the items of a list from `i` on, which were just seen. -/
@[extern c inline "({ size_t* n_ = (size_t*)#1; for (size_t i_ = #2; i_ < n_[5]; i_++) { size_t* q_ = ((size_t**)n_[4])[i_]; if (q_ && (int32_t)q_[0] >= 0 && (((size_t*)q_[1])[21] >> 40 & 1)) q_[-6] = n_[7]; } lean_box(0); })"]
private opaque notePrim (n i : USize) : BaseIO Unit
@[noinline] def noteItems (n i : USize) : BaseIO Unit := do
  notePrim n i
  poke (n + 112) (← heldFreed)
/-- Write the size of a dict or a set (third field of `Dict` and of `PSet`) into its block; for a list, is its Array another one? False in the middle of a change. -/
@[extern c inline "({ size_t* n_ = (size_t*)#1; size_t* p_ = (size_t*)n_[2]; lean_object* v_ = ((lean_ref_object*)n_[7])->m_value; uint8_t r_ = 0; \
  if (!lean_is_scalar(v_)) { if (n_[8] == 0) r_ = (size_t)v_ != n_[3]; else { lean_object* k_ = lean_ctor_get(v_, 2); *(size_t*)((char*)p_ + n_[6]) = lean_unbox(k_); } } r_; })"]
private opaque writePrim (n : USize) : BaseIO Bool
@[noinline] def writeNode (n : USize) : BaseIO Bool := writePrim n
/-- The size of the dict or set in the cell `r`, written at this address. -/
@[extern c inline "({ lean_object* v_ = ((lean_ref_object*)#1)->m_value; if (!lean_is_scalar(v_)) *(size_t*)#2 = lean_unbox(lean_ctor_get(v_, 2)); lean_box(0); })"]
private opaque writeSizePrim (r at_ : USize) : BaseIO Unit
@[noinline] def writeSize (r at_ : USize) : BaseIO Unit := writeSizePrim r at_
/-- In the ring of `ringDirty` as long as Lean changed dicts or sets that have no node since C ran. There is most often one, which C code changes itself: its
cell is at 16 and its block at 24. The cells of the others are in `sizesDue`. -/
initialize sizesNode : USize ← calloc 120
initialize sizesDue : Cell (Array USize) ← mkCell #[]
/-- First bytearray from `n` on whose bytes others share or have no room for a final zero, or 0. The place of the bytes is written on the way. -/
@[extern c inline "({ size_t* n_ = (size_t*)#1; for (; n_; n_ = #2 ? 0 : (size_t*)n_[0]) { size_t* p_ = (size_t*)n_[2]; lean_object* v_ = ((lean_ref_object*)n_[7])->m_value; \
  if (lean_is_scalar(v_)) continue; \
  if (!n_[6]) { if (!lean_is_exclusive(v_) || lean_to_sarray(v_)->m_capacity <= lean_sarray_size(v_)) break; lean_sarray_cptr(v_)[lean_sarray_size(v_)] = 0; } p_[2] = n_[5] = lean_sarray_size(v_); p_[3] = lean_to_sarray(v_)->m_capacity; p_[4] = p_[5] = (size_t)lean_sarray_cptr(v_); } (size_t)n_; })"]
private opaque walkOutPrim (n : USize) (one : Bool) : BaseIO USize
@[extern c inline "({ size_t n_ = lean_sarray_size(#1); lean_object* b_ = lean_alloc_sarray(1, n_, n_ + 1); __builtin_memcpy(lean_sarray_cptr(b_), lean_sarray_cptr(#1), n_); b_; })"]
private opaque roomyPrim (b : @& ByteArray) : ByteArray
/-- A copy that nobody shares, with room for the zero that C wants after the bytes. -/
@[noinline] def roomy (b : ByteArray) : ByteArray := roomyPrim b
@[noinline] def walkOut (n : USize) : BaseIO USize := walkOutPrim n false
/-- The same for `n` alone. -/
@[noinline] def walkOne (n : USize) : BaseIO USize := walkOutPrim n true
/-- C code may give another size to a bytearray by itself, within the room that `ob_alloc` shows (`Py_SET_SIZE`): from `n` on, those that got one take it. -/
-- writes: the size of bytes that nobody shares, which hold no reference
@[extern c inline "({ for (size_t* n_ = (size_t*)#1; n_; n_ = (size_t*)n_[0]) { size_t* p_ = (size_t*)n_[2]; if (p_[2] == n_[5]) continue; \
  lean_object* v_ = ((lean_ref_object*)n_[7])->m_value; if (lean_is_scalar(v_) || !lean_is_exclusive(v_) || p_[2] > lean_to_sarray(v_)->m_capacity) continue; \
  lean_to_sarray(v_)->m_size = n_[5] = p_[2]; } lean_box(0); })"]
private opaque walkInPrim (n : USize) : BaseIO Unit
@[noinline] def walkIn (n : USize) : BaseIO Unit := walkInPrim n
/-- First bytearray. -/
initialize syncHead : Cell USize ← mkCell 0
/-- Before C runs: Lean changed this dict, which may have lent what it does not have any more (`Capi/Dict.lean`). -/
initialize settleHook : Cell (USize → U → BaseIO Unit) ← mkCell fun _ _ => pure ()
/-- Cells of lists from which C took an item. -/
initialize lookSoon : Cell (Array USize) ← mkCell #[]
/-- First node of a cell; its key is never one of the table of mirrors, since cells are aligned. -/
def nodesOf (r : USize) : BaseIO USize := table 0 0 (r + 3) 0
/-- Nodes by object: key + 1 of the object, never a key of the table of mirrors since objects are aligned. -/
def nodeOf (p : USize) : BaseIO USize := table 0 0 (p + 1) 0

/-- `bf_getbuffer`, given as its address, called for an object with flags: `__buffer__` of a type in C. -/
initialize wrapBuffer : Cell (Value → USize → USize → M Value) ← mkCell fun _ _ _ => pure .none
/-- What other files do once at the end of `start`. -/
initialize startHooks : Cell (Array (M Unit)) ← mkCell #[]
/-- References to give back once the lists are written. -/
initialize lateRefs : Cell (Array USize) ← mkCell #[]
/-- Give back the reference of a block to its type; the last one at the next safe point. -/
def typeBack (ty : USize) : BaseIO Unit := do
  let n ← peek ty
  if neg32 n then return
  if n > 1 then poke ty (n - 1) else lateRefs.modify (·.push ty)
/-- Long lists and tuples whose blocks stay between two calls, with their sizes (see `keepBig`), the oldest first. -/
initialize kept : Cell (Array (USize × Nat)) ← mkCell #[]
def keptItems : Nat := 1000000
/-- `ma_version_tag` (PEP 509): numbers given to dicts that C sees, new ones once Lean wrote into them. -/
@[extern c inline "({ static size_t last_; last_ += 256; (void)#1; last_; })"] private opaque nextTagPrim (u : Unit) : BaseIO USize
@[noinline] def nextDictTag : BaseIO USize := nextTagPrim ()
/-- The numbers of the last dicts whose blocks went: they take them again, if their cells are still marked as unchanged. -/
initialize goneTags : Cell (Array (USize × USize)) ← mkCell #[]
/-- Another class may come to the address of this one: `PyLean_types_gone` counts them (`Capi/Dict.lean`). -/
@[extern c inline "({ extern size_t PyLean_types_gone; \n%:ifdef __APPLE__\n__asm__(\".comm _PyLean_types_gone,8,3\");\n%:else\n__asm__(\".comm PyLean_types_gone,8,8\");\n%:endif\n PyLean_types_gone++; lean_box(0); })"] private opaque typeGonePrim (u : Unit) : BaseIO Unit
@[noinline] def typeGone : BaseIO Unit := typeGonePrim ()
/-- Is the cell marked with some of these bits? -/
@[extern c inline "(uint8_t)((((lean_object*)#1)->m_other & #2) != 0)"] private opaque markedPrim (r : USize) (bits : UInt32) : BaseIO Bool
/-- Has the cell one of these marks? -/
@[noinline] def marked (r : USize) (bits : UInt32) : BaseIO Bool := markedPrim r bits
/-- Has a node ever been made for a dict or a set? Only instances of their subclasses have one: the block of the dict itself is found by the address of its cell. -/
initialize sizeNodes : Cell Bool ← mkCell false
/-- Number for a dict that gets a block, before its cell is marked. -/
def dictTag (r : USize) : BaseIO USize := do
  if ← markedPrim r 2 then
    let n ← nodesOf r
    if n != 0 then return ← peek ((← peek (n + 16)) + Off.dict.ma_version_tag)
    let p ← mirrorGet r
    if p != 0 then
      let t ← peek (p + Off.dict.ma_version_tag)
      if t != 0 then return t
    if let some (_, t) := (← goneTags.get).findRev? (·.1 == r) then return t
  nextDictTag
/-- The block of a dict goes, whose cell stays marked: a change will tell that the number is void. -/
def tagGone (r p : USize) : BaseIO Unit := do
  let t ← peek (p + Off.dict.ma_version_tag)
  goneTags.modify fun a => (if a.size ≥ 64 then a.extract 32 a.size else a).push (r, t)
/-- Stop following an object. -/
def dropNode (p : USize) : BaseIO Unit := do
  let n ← nodeOf p
  if n != 0 then
    if (← peek (n + 64)) == 2 then
      let next ← peek n
      let prev ← peek (n + 8)
      if prev == 0 then syncHead.set next else poke prev next
      if next != 0 then poke (next + 8) prev
    else
      discard <| ringOp ringSeen 1 n
      discard <| ringOp ringDirty 1 n
      -- out of the nodes of its cell
      let r ← peek (n + 56)
      let next ← peek (n + 72)
      let mut q ← nodesOf r
      if q == n then
        if next == 0 then
          discard <| table 0 2 (r + 3) 0
          if ← andAlso ((← peek (n + 64)) == 1) (return (← peek (n + 48)) == Off.dict.ma_used) then
            tagGone r p
            markCell r 0 1
          else if (← peek (n + 64)) == 0 || (← mirrorGet r) == 0 then markCell r 0 3
        else discard <| table 0 1 (r + 3) next
      else
        while ← andAlso (q != 0) (return (← peek (q + 72)) != n) do q ← peek (q + 72)
        if q != 0 then poke (q + 72) next
    discard <| table 0 2 (p + 1) 0
    dropWord (← peek (n + 24))
    cfree (← peek (n + 32))
    cfree n

/-- Types with a mirror of their class: `ob_type` of new blocks. -/
def newBlock (ty size : USize) : BaseIO USize := do
  let p ← blockOwn size
  poke p 1
  poke (p + 8) ty
  incRef ty
  return p

@[extern c inline "({ extern char _Py_NoneStruct[]; (size_t)_Py_NoneStruct; })"] private opaque noneP (u : Unit) : USize
@[extern c inline "({ extern char _Py_TrueStruct[]; (size_t)_Py_TrueStruct; })"] private opaque trueP (u : Unit) : USize
@[extern c inline "({ extern char _Py_FalseStruct[]; (size_t)_Py_FalseStruct; })"] private opaque falseP (u : Unit) : USize
@[extern c inline "({ extern char _Py_EllipsisObject[]; (size_t)_Py_EllipsisObject; })"] private opaque ellipsisP (u : Unit) : USize
@[extern c inline "({ extern char _Py_NotImplementedStruct[]; (size_t)_Py_NotImplementedStruct; })"] private opaque notImplP (u : Unit) : USize
@[extern c inline "({ extern char _PyLean_ints[]; (size_t)_PyLean_ints; })"] private opaque intsP (u : Unit) : USize
@[extern c inline "({ extern char PyLong_Type[]; (size_t)PyLong_Type; })"] private opaque intTyP (u : Unit) : USize
@[extern c inline "({ extern char PyFloat_Type[]; (size_t)PyFloat_Type; })"] private opaque floatTyP (u : Unit) : USize
@[extern c inline "({ extern char PyUnicode_Type[]; (size_t)PyUnicode_Type; })"] private opaque strTyP (u : Unit) : USize
@[extern c inline "({ extern char PyBytes_Type[]; (size_t)PyBytes_Type; })"] private opaque bytesTyP (u : Unit) : USize
@[extern c inline "({ extern char PyTuple_Type[]; (size_t)PyTuple_Type; })"] private opaque tupleTyP (u : Unit) : USize
@[extern c inline "({ extern char PyList_Type[]; (size_t)PyList_Type; })"] private opaque listTyP (u : Unit) : USize
@[extern c inline "({ extern char PyDict_Type[]; (size_t)PyDict_Type; })"] private opaque dictTyP (u : Unit) : USize
@[extern c inline "({ extern char PySet_Type[]; (size_t)PySet_Type; })"] private opaque setTyP (u : Unit) : USize
@[extern c inline "({ extern char PyCFunction_Type[]; (size_t)PyCFunction_Type; })"] opaque cfuncTyP (u : Unit) : USize
@[extern c inline "({ extern char PyCell_Type[]; (size_t)PyCell_Type; })"] opaque cellTyP (u : Unit) : USize
@[extern c inline "({ extern char PyCapsule_Type[]; (size_t)PyCapsule_Type; })"] opaque capsuleTyP (u : Unit) : USize
@[noinline] def intTy : BaseIO USize := return intTyP ()
@[noinline] def floatTy : BaseIO USize := return floatTyP ()
@[noinline] def strTy : BaseIO USize := return strTyP ()
@[noinline] def bytesTy : BaseIO USize := return bytesTyP ()
@[noinline] def tupleTy : BaseIO USize := return tupleTyP ()
@[noinline] def listTy : BaseIO USize := return listTyP ()
@[noinline] def dictTy : BaseIO USize := return dictTyP ()
@[noinline] def setTy : BaseIO USize := return setTyP ()
@[extern c inline "({ extern size_t lp_zeroed(size_t); size_t* q_ = (size_t*)lp_zeroed(#2 + 48); extern size_t lp_calloc(size_t); if (!q_) q_ = (size_t*)lp_calloc(#2 + 48); \
  size_t* t_ = (size_t*)#1; q_[6] = 1; q_[7] = (size_t)t_; if ((int32_t)t_[0] >= 0) t_[0]++; (size_t)(q_ + 6); })"]
private opaque quickNewPrim (ty size : USize) : BaseIO USize
/-- `newBlock`, faster. -/
@[noinline] def quickNew (ty size : USize) : BaseIO USize := quickNewPrim ty size
/-- Copy `n` references, which are counted. -/
@[extern c inline "({ size_t* t_ = (size_t*)#1; size_t* s_ = (size_t*)#2; for (size_t i_ = 0; i_ < #3; i_++) { size_t* o_ = (size_t*)s_[i_]; t_[i_] = (size_t)o_; if (o_ && (int32_t)o_[0] >= 0) o_[0]++; } lean_box(0); })"]
private opaque copyPrim (to from_ n : USize) : BaseIO Unit
@[noinline] def copyRefs (to from_ n : USize) : BaseIO Unit := copyPrim to from_ n
def noneC : USize := noneP ()
def trueC : USize := trueP ()
def falseC : USize := falseP ()
/-- The small int number `i`, from -5 on. -/
def smallAt (i : USize) : USize := intsP () + 48 + i * 80
def smallInt (n : Int) : USize := intsP () + 48 + (n + 5).toNat.toUSize * 80

/-- Digits of an `int`, 30 bits each. -/
def digitsOf (n : Nat) : Array UInt32 := Id.run do
  if n < 0x40000000 then return if n == 0 then #[] else #[n.toUInt32]
  let mut n := n
  let mut a := #[]
  while n != 0 do
    a := a.push (n % 0x40000000).toUInt32
    n := n / 0x40000000
  return a
def fillInt (p : USize) (n : Int) : BaseIO Unit := do
  let ds := digitsOf n.natAbs
  poke (p + Off.long.lv_tag) (ds.size.toUSize * 8 + (if n < 0 then 2 else if n == 0 then 1 else 0))
  let mut q := p + Off.long.ob_digit
  for d in ds do poke32 q d; q := q + 4
/-- Block of an int of 60 bits at most, which is not one of the small ints, or 0. -/
@[extern c inline "({ int64_t n_ = (int64_t)#1; uint64_t a_ = n_ < 0 ? -(uint64_t)n_ : (uint64_t)n_; size_t r_ = 0; \
  if (a_ >> 60 == 0) { extern size_t lp_zeroed(size_t); extern char PyLong_Type[]; size_t* q_ = (size_t*)lp_zeroed(48 + 32); extern size_t lp_calloc(size_t); if (!q_) q_ = (size_t*)lp_calloc(48 + 32); \
    q_[6] = 1; q_[7] = (size_t)PyLong_Type; q_[8] = (a_ >> 30 ? 16 : 8) | (n_ < 0 ? 2 : 0); ((uint32_t*)q_)[18] = a_ & 0x3fffffff; ((uint32_t*)q_)[19] = a_ >> 30; r_ = (size_t)(q_ + 6); } r_; })"]
private opaque intPrim (n : USize) : BaseIO USize
/-- Value of an int that is not a big number for Lean, or 1 << 63. -/
@[extern c inline "(lean_is_scalar(#1) ? (size_t)lean_scalar_to_int64(#1) : (size_t)1 << 63)"] private opaque scalarPrim (n : @& Int) : BaseIO USize
/-- An `int`: it has no Lean value, which its first use reads each time. -/
def newInt (n : Int) : BaseIO USize := do
  let m ← scalarPrim n
  if m != (1 : USize) <<< 63 then
    if m + 5 < 262 then return smallAt (m + 5)
    return ← intPrim m
  let k := if n.natAbs < 0x1000000000000000 then 2 else Nat.log2 n.natAbs / 30 + 1
  let p ← quickNew (← intTy) (Off.long.ob_digit + k.toUSize * 4)
  fillInt p n
  return p
/-- The same for a signed number of 64 bits. -/
def intOf (n : USize) : BaseIO USize := do
  if n + 5 < 262 then return smallAt (n + 5)
  let r ← intPrim n
  if r != 0 then return r else newInt (Ffi.toI n)
def newFloat (x : Float) : BaseIO USize := do
  let p ← quickNew (← floatTy) 24
  pokeF (p + Off.float.ob_fval) x
  return p
def readInt (p : USize) : BaseIO Int := do
  let tag ← peek (p + Off.long.lv_tag)
  if tag < 24 then
    if tag < 8 then return 0
    let d := (← peek32 (p + Off.long.ob_digit)).toUSize
    let d ← if tag < 16 then pure d else pure (d ||| ((← peek32 (p + Off.long.ob_digit + 4)).toUSize <<< 30))
    return if tag &&& 3 == 2 then -(d.toNat : Int) else d.toNat
  let n := (tag >>> 3).toNat
  let mut r : Nat := 0
  for i in [0:n] do r := r <<< 30 ||| (← peek32 (p + Off.long.ob_digit + (n - 1 - i).toUSize * 4)).toNat
  return if tag &&& 3 == 2 then -(r : Int) else r

/-- Is the number of the block another than `n`? The digits of 30 bits against the words of the number, without making one: at each crossing. The layout of a
number of Lean that is not small is said in `Dec.lean`. -/
@[extern c inline "({ b_lean_obj_arg n_ = #1; const size_t t_ = ((const size_t*)#2)[2]; const uint32_t* d_ = (const uint32_t*)(#2 + 24); size_t k_ = t_ >> 3, m_ = 0; uint64_t one_ = 0; \
  const uint64_t* w_ = &one_; int neg_ = 0; if ((t_ & 3) == 1) k_ = 0; \
  if (lean_is_scalar(n_)) { int64_t v_ = lean_scalar_to_int64(n_); neg_ = v_ < 0; one_ = neg_ ? -(uint64_t)v_ : (uint64_t)v_; m_ = one_ != 0; } \
  else { int s_ = ((const int*)n_)[3]; neg_ = s_ < 0; m_ = neg_ ? -(size_t)s_ : (size_t)s_; w_ = ((const uint64_t* const*)n_)[2]; } \
  uint8_t r_ = m_ != 0 && ((t_ & 3) == 2) != neg_; size_t bits_ = m_ ? 64 * m_ - __builtin_clzll(w_[m_ - 1]) : 0; \
  if ((bits_ + 29) / 30 != k_) r_ = 1; \
  for (size_t i_ = 0; i_ < k_ && !r_; i_++) { size_t b_ = i_ * 30, q_ = b_ >> 6, o_ = b_ & 63; uint64_t x_ = w_[q_] >> o_; if (o_ > 34 && q_ + 1 < m_) x_ |= w_[q_ + 1] << (64 - o_); \
    r_ = (x_ & 0x3fffffff) != d_[i_]; } r_; })"]
private opaque otherInt (n : @& Int) (p : USize) : BaseIO Bool
/-- Has C changed the `int` that it got since it was read? -/
@[noinline] def renumbered (p : USize) (n : Int) : BaseIO Bool := otherInt n p

-- Texts that are not ASCII, between the UTF-8 of Lean and the characters of 1, 2 or 4 bytes of CPython. In C: one character at a time in Lean takes some
-- hundreds of instructions. How a lone surrogate is held, and what stands for itself: `Points.lean`.
/-- Bytes for each character of such a text. -/
@[extern c inline "({ const uint8_t* b_ = (const uint8_t*)lean_string_cstr(#1); const uint8_t* e_ = b_ + lean_string_size(#1) - 1; size_t k_ = 1; \
  while (b_ < e_) { uint8_t c_ = *b_; if (c_ < 0xC4) b_++; else if (c_ < 0xF0) { k_ = 2; b_ += 2; } else { \
    uint32_t x_ = (c_ & 7) << 18 | (b_[1] & 63) << 12 | (b_[2] & 63) << 6 | (b_[3] & 63); if (x_ - 0x10F000 < 0x800) { k_ = 2; b_ += 4; } else { k_ = 4; break; } } } k_; })"]
private opaque widePrim (s : @& String) : USize
@[noinline] def wideOf (s : String) : USize := widePrim s
/-- Write them at `q`, with `k` bytes each. -/
@[extern c inline "({ const uint8_t* b_ = (const uint8_t*)lean_string_cstr(#2); const uint8_t* e_ = b_ + lean_string_size(#2) - 1; size_t q_ = #1, k_ = #3; \
  while (b_ < e_) { uint32_t x_ = *b_; if (x_ < 0x80) b_++; else if (x_ < 0xE0) { x_ = (x_ & 31) << 6 | (b_[1] & 63); b_ += 2; } \
    else if (x_ < 0xF0) { x_ = (x_ & 15) << 12 | (b_[1] & 63) << 6 | (b_[2] & 63); b_ += 3; } \
    else { x_ = (x_ & 7) << 18 | (b_[1] & 63) << 12 | (b_[2] & 63) << 6 | (b_[3] & 63); b_ += 4; if (x_ == 0x10F800) { x_ = 0x100000 | (b_[1] & 63) << 12 | (b_[2] & 63) << 6 | (b_[3] & 63); b_ += 4; } else if (x_ - 0x10F000 < 0x800) x_ = x_ - 0x10F000 + 0xD800; } \
    if (k_ == 1) *(uint8_t*)q_ = x_; else if (k_ == 2) *(uint16_t*)q_ = x_; else *(uint32_t*)q_ = x_; q_ += k_; } lean_box(0); })"]
private opaque putWidePrim (q : USize) (s : @& String) (k : USize) : BaseIO Unit
@[noinline] def putWide (q : USize) (s : String) (k : USize) : BaseIO Unit := putWidePrim q s k
/-- The text of `n` characters of `k` bytes at `q`. What is no code point becomes 0, as with `Char.ofNat`. -/
@[extern c inline "({ size_t q_ = #1, k_ = #2, n_ = #3, z_ = 0; lean_object* r_ = 0; uint8_t* o_ = 0; size_t e_ = 0; \
  for (int t_ = 0; t_ < 2; t_++) { for (size_t i_ = 0; i_ < n_; i_++) { uint32_t x_ = k_ == 1 ? ((uint8_t*)q_)[i_] : k_ == 2 ? ((uint16_t*)q_)[i_] : ((uint32_t*)q_)[i_]; \
      if (x_ - 0xD800 < 0x800) x_ += 0x10F000 - 0xD800; else if (x_ > 0x10FFFF) x_ = 0; \
      else if (x_ - 0x10F000 <= 0x800) { if (!o_) { z_ += 4; e_++; } else { *o_++ = 0xF4; *o_++ = 0x8F; *o_++ = 0xA0; *o_++ = 0x80; } } \
      if (!o_) z_ += x_ < 0x80 ? 1 : x_ < 0x800 ? 2 : x_ < 0x10000 ? 3 : 4; \
      else if (x_ < 0x80) *o_++ = x_; else if (x_ < 0x800) { *o_++ = 0xC0 | x_ >> 6; *o_++ = 0x80 | (x_ & 63); } \
      else if (x_ < 0x10000) { *o_++ = 0xE0 | x_ >> 12; *o_++ = 0x80 | (x_ >> 6 & 63); *o_++ = 0x80 | (x_ & 63); } \
      else { *o_++ = 0xF0 | x_ >> 18; *o_++ = 0x80 | (x_ >> 12 & 63); *o_++ = 0x80 | (x_ >> 6 & 63); *o_++ = 0x80 | (x_ & 63); } } \
    if (!o_) { r_ = lean_alloc_string(z_ + 1, z_ + 1, n_ + e_); o_ = (uint8_t*)lean_string_cstr(r_); o_[z_] = 0; } } r_; })"]
private opaque wideStrPrim (q k n : USize) : BaseIO String
@[noinline] def wideStr (q k n : USize) : BaseIO String := wideStrPrim q k n
/-- Bytes per character and length of a text, whether it is ASCII. -/
@[inline] def strShape (s : String) : USize × Nat × Bool :=
  if s.utf8ByteSize == s.length then (1, s.length, true) else (wideOf s, lenP s, false)
def strState (kind : USize) (ascii : Bool) : UInt32 := (kind.toUInt32 <<< 2) ||| 32 ||| ((if ascii then 64 else 0) : UInt32)
def strBlockSize (kind : USize) (n : Nat) (ascii : Bool) : USize := (if ascii then asciiSize else compactSize) + (n + 1).toUSize * kind
def fillStr (p : USize) (s : String) (kind : USize) (n : Nat) (ascii : Bool) : BaseIO Unit := do
  poke (p + Off.ascii.length) n.toUSize
  poke (p + Off.ascii.hash) (0 - 1)
  poke32 (p + Off.ascii.state) (strState kind ascii)
  if ascii then putBytes (p + asciiSize) s.toUTF8 else
    putWide (p + compactSize) s kind
/-- Address of the characters of a `str` (`PyUnicode_DATA`), their size and their number. -/
def strData (p : USize) : BaseIO (USize × USize × USize) := do
  let st ← peek32 (p + Off.ascii.state)
  let kind := ((st >>> 2) &&& 7).toUSize
  let data ← if st &&& 0x20 == 0 then peek (p + Off.uni.data) else pure (p + (if st &&& 0x40 != 0 then asciiSize else compactSize))
  return (data, kind, ← peek (p + Off.ascii.length))
/-- Text of `n` bytes of ASCII. -/
@[extern c inline "lean_mk_string_unchecked((const char*)#1, #2, #2)"] private opaque asciiStrPrim (p n : USize) : BaseIO String
def readStr (p : USize) : BaseIO String := do
  let state ← peek32 (p + Off.ascii.state)
  if state &&& 0x60 == 0x60 then return ← asciiStrPrim (p + asciiSize) (← peek (p + Off.ascii.length))
  let (data, kind, n) ← strData p
  if state &&& 0x40 != 0 then return (String.fromUTF8? (← getBytes data n)).getD ""
  wideStr data kind n

/-- Is this the function of a function in C bound to an object? Not of a `method` made from it (`methodOf`). -/
def cBound (f : Value) : Bool := match f with | .bi _ k _ => k < 8 | _ => false
/-- Payloads whose blocks other files know how to fill: room needed, and what fills a block given its value. -/
initialize moreFill : Cell (Array (Value → Value → USize → BaseIO Unit)) ← mkCell (Array.replicate 5 fun _ _ _ => pure ())
/-- Which of `moreFill`, `moreFree` and `moreRest` a value is for, 5 if there is none: 0 functions in Python, 1 those in C and their descriptors, 2 what only its
module knows (code objects, cells, dates…), 3 memoryviews, 4 weak references. Each has functions of its own: asking them all at each block costs more than most blocks. -/
@[inline] def moreKind (v pay : Value) : Nat := match v with
  | .func _ => 0
  | .bi .. | .meth .. | .desc .. => 1
  | _ => match pay with
    | .opq _ => 2 | .mview _ => 3 | .weak _ => 4
    | _ => 5
/-- Fill what other files know of a block. -/
def fillMore (v pay : Value) (p : USize) : BaseIO Unit := do
  if let some f := (← moreFill.get)[moreKind v pay]? then f v pay p
/-- One more function that fills the blocks of a kind, after those that it has. -/
def moreFill.also (kind : Nat) (f : Value → Value → USize → BaseIO Unit) : BaseIO Unit := do
  let old := (← moreFill.get)[kind]!
  moreFill.modify (·.set! kind fun v pay p => do old v pay p; f v pay p)
/-- Completes the block of a class: its slots. -/
initialize fillType : Cell (Value → USize → BaseIO Unit) ← mkCell fun _ _ => pure ()

/-- Value of the block of a method in C and its object, which `boundC` made. -/
initialize readBound : Cell (USize → M Value) ← mkCell fun _ => return .unbound
/-- Type of `AttributeError`, once C code has got one (`noAttrC`). -/
initialize attrErr : Cell USize ← mkCell 0
/-- Fields that own a reference in the blocks that have no value, and which are made here: `boundC`, `noAttrC`. -/
def rawFields (ty : USize) : BaseIO (List USize) := do
  if ty == cfuncTyP () then return [Off.cfunc.m_self]
  if ty == (← attrErr.get) then return [Off.exc.args, Off.exc.traceback, Off.exc.context, Off.exc.cause, Off.excAttr.obj, Off.excAttr.name]
  return []

/-- Class, block and value read from it: the value of an instance with more fields (`structseq.c`). -/
initialize readMore : Cell (Value → USize → Value → M Value) ← mkCell fun _ _ v => return v

/-- What CPython's own classes are: symbol, `tp_flags`, `tp_basicsize`, `tp_itemsize`, `tp_dictoffset`, `tp_weaklistoffset`, `tp_vectorcall_offset`. -/
structure TypeInfo where
  sym : String
  flags : Nat
  basic : Nat
  item : Nat
  dict : Int
  weak : Int
  vector : Nat
  /-- Slots that the class has in CPython, with spaces between them. -/
  slots : String
  /-- `tp_name` -/
  tpName : String := ""
  /-- Name of `ht_module`, which `PyType_FromModuleAndSpec` was given, empty if there is none. -/
  owner : String := ""
def typeText : String := include_str "types.txt"
/-- The type of a class is being made, from what the interpreter alone knows of the class. -/
initialize asking : Cell Bool ← mkCell false
/-- `tp_basicsize` on macOS with Apple's processors, where `long double` has 8 bytes and `ffi_cif` one word more, of the types that hold them; `types.txt` has the sizes of Linux. -/
def macSize (name : String) (n : Nat) : Nat :=
  if name == "_ctypes.CThunkObject" then n + 8
  else if ["_ctypes._CData", "_ctypes.Structure", "_ctypes.Union", "_ctypes._Pointer", "_ctypes.Array", "_ctypes._SimpleCData", "_ctypes.CFuncPtr", "_ctypes.CArgObject"].contains name then n - 8
  else n
def typeInfos : Thunk (Std.HashMap String TypeInfo) := Thunk.mk fun _ => Id.run do
  let mut m := {}
  for l in Uni.split1 typeText '\n' do
    match Uni.split1 l '|' with
    | sym :: name :: tp :: _ :: flags :: basic :: item :: dict :: weak :: vector :: more =>
      let i (s : String) := (s.toInt?).getD 0
      m := m.insert name { sym := if sym == "-" then "" else sym, flags := (i flags).toNat, basic := if Ffi.isMac then macSize name (i basic).toNat else (i basic).toNat, item := (i item).toNat, dict := i dict, weak := i weak, vector := (i vector).toNat, slots := more.getD 1 "", tpName := tp, owner := more.getD 2 "" }
    | _ => pure ()
  return m
/-- Symbol of a class made for one, by the address of its cell. -/
initialize symbolOf : Cell (Std.HashMap USize String) ← mkCell {}

@[extern c inline "({ extern char PyFrame_Type[]; (size_t)PyFrame_Type; })"] private opaque frameTyP (u : Unit) : USize
/-- Number of the stack in whose pool the block of a frame was put. -/
initialize framePool : Cell (Std.HashMap USize USize) ← mkCell {}
/-- The block of an object of this type ends: its address may be the one of something else later. -/
def frameGone (p ty : USize) : BaseIO Unit := do if ty == frameTyP () then framePool.modify (·.erase p)
-- offsets in `PyCodeObject`, `PyFunctionObject`
abbrev Off.code.co_names : USize := 32
abbrev Off.code.co_flags : USize := 48
abbrev Off.code.co_argcount : USize := 52
abbrev Off.code.co_posonlyargcount : USize := 56
abbrev Off.code.co_kwonlyargcount : USize := 60
abbrev Off.code.co_firstlineno : USize := 68
abbrev Off.code.co_nlocalsplus : USize := 72
abbrev Off.code.co_nlocals : USize := 80
abbrev Off.code.co_ncellvars : USize := 84
abbrev Off.code.co_nfreevars : USize := 88
abbrev Off.code.co_filename : USize := 112
abbrev Off.code.co_name : USize := 120
abbrev Off.code.co_qualname : USize := 128
abbrev Off.func.func_globals : USize := 16
abbrev Off.func.func_builtins : USize := 24
abbrev Off.func.func_name : USize := 32
abbrev Off.func.func_qualname : USize := 40
abbrev Off.func.func_code : USize := 48
abbrev Off.func.func_defaults : USize := 56
abbrev Off.func.func_kwdefaults : USize := 64
abbrev Off.func.func_closure : USize := 72
abbrev Off.func.func_module : USize := 104
abbrev Off.func.func_annotations : USize := 112
/-- In the word of the sleeping block of a code object: it still owns its texts, which never change; of a function in Python: its names and that of its module, compared when
it wakes. C code that calls functions in Python gives them back each time, and to fill these blocks again was most of the price of such a call. Nothing else
is kept that way: these texts hold nothing. -/
def codeRest : USize := (1 : USize) <<< 27
def funcRest : USize := (1 : USize) <<< 28
def restFields (w : USize) : List USize :=
  if w &&& codeRest != 0 then [Off.code.co_filename, Off.code.co_name, Off.code.co_qualname, Off.code.co_names]
  else if w &&& funcRest != 0 then [Off.func.func_name, Off.func.func_qualname, Off.func.func_module] else []
/-- In the word of a sleeping block: it still has what C reads in it without a function (`staysFull`), and owns the object at 24, that at 32. -/
def fullBit : USize := (1 : USize) <<< 24
def held24 : USize := (1 : USize) <<< 25
def held32 : USize := (1 : USize) <<< 26
/-- The references that a sleeping block owns, given back. `w` is its word. -/
def emptySleeper (p w : USize) : BaseIO Unit := do
  if w &&& fullBit != 0 then
    if w &&& held24 != 0 then
      let q ← peek (p + 24)
      lateRefs.modify (·.push q)
    if w &&& held32 != 0 then
      let q ← peek (p + 32)
      lateRefs.modify (·.push q)
  for o in restFields w do
    let q ← peek (p + o)
    if q != 0 then lateRefs.modify (·.push q)
/-- Takes charge of the block of an object that ended if C code is still to be told of that (`Observe.lean`). -/
initialize lastHolder : Cell (Option (USize → BaseIO Bool)) ← mkCell none
/-- Free a sleeping block, unless C has a reference to it that it took by itself: what uses that one will raise. -/
def endSleeper (p : USize) : BaseIO Unit := do
  if let some holds ← lastHolder.get then if ← holds p then return
  numAsleep.modify (· - 1)
  poke (keyAt p) 0
  if (← peek32 p) == 1 then
    let ty ← tyOf p
    frameGone p ty
    if (← peek (heldAt p)) != 0 then discard <| heldFreed 1
    emptySleeper p (← peek (workAt p))
    cfree (p - prefixSize)
    typeBack ty
/-- Note the mirror of the value with this key; nothing else writes one into the table. The key is often the address of what Lean has just made, where
something may have ended that has a sleeping block: without its place in the table nothing would find that one again. -/
def mirrorSet (key p : USize) : BaseIO Unit := do
  let old ← table 0 1 key p
  if old != 0 && old != p then if ← asleep old then endSleeper old
/-- Is there, at this address, the cell of an object that has a sleeping block? The mark 4 is in the header, which a new cell at the same place writes. -/
@[extern c inline "({ size_t h_ = *(size_t*)#1; (uint8_t)(h_ >> 56 == 253 && (h_ >> 50 & 1)); })"] private opaque ownsPrim (r : USize) : BaseIO Bool
@[noinline] def ownsSleeper (r : USize) : BaseIO Bool := ownsPrim r
@[extern c inline "((uint8_t)(#1 % 8 == 0 && mi_is_in_heap_region((void*)#1)))"] private opaque inHeapPrim (a : USize) : BaseIO Bool
@[noinline] def inHeap (a : USize) : BaseIO Bool := inHeapPrim a
/-- Is the object still there whose sleeping block has this key? -/
def stillThere (key : USize) : BaseIO Bool := do
  let r := key &&& ~~~7
  if ← inHeap r then ownsSleeper r else return false
/-- Growing arrays of words: [number, room, address, 1 once there was no memory]. When there is no more, what finds no room is left out; there is room for
one node of a graph (`Collect.lean`) at least, in the array of nodes, as long as this did not happen. The room comes from where the collector has its own (`Gc.grow`):
near a limit of addresses the system gives none. -/
@[extern c inline "({ extern size_t lp_gc_grow(size_t, size_t, size_t); size_t* v_ = (size_t*)#1; if (v_[0] + 8 > v_[1] && !v_[3]) { size_t n_ = v_[1] ? 2 * v_[1] : 1024, p_ = lp_gc_grow(v_[2], 8 * v_[0], 8 * n_); \
  if (p_) { v_[1] = n_; v_[2] = p_; } else v_[3] = 1; } if (v_[0] < v_[1]) ((size_t*)v_[2])[v_[0]++] = #2; lean_box(0); })"]
private opaque pushPrim (v x : USize) : BaseIO Unit
@[noinline] def pushWord (v x : USize) : BaseIO Unit := pushPrim v x
/-- The words that are not 0 among `n` at an address. -/
@[extern c inline "({ extern size_t lp_gc_grow(size_t, size_t, size_t); size_t* v_ = (size_t*)#1; size_t* q_ = (size_t*)#2; for (size_t i_ = 0; i_ < #3; i_++) if (q_[i_]) { \
  if (v_[0] + 8 > v_[1] && !v_[3]) { size_t n_ = v_[1] ? 2 * v_[1] : 1024, p_ = lp_gc_grow(v_[2], 8 * v_[0], 8 * n_); if (p_) { v_[1] = n_; v_[2] = p_; } else v_[3] = 1; } \
  if (v_[0] < v_[1]) ((size_t*)v_[2])[v_[0]++] = q_[i_]; } lean_box(0); })"]
private opaque pushAllPrim (v at_ n : USize) : BaseIO Unit
@[noinline] def pushWords (v at_ n : USize) : BaseIO Unit := pushAllPrim v at_ n
/-- A new one with room for `n` words at once, if there is; 0 without memory. -/
def newWords (n : USize := 0) : BaseIO USize := do
  let v ← calloc 32
  if v != 0 && n > 1024 then
    let p ← Gc.grow 0 0 (8 * n)
    if p != 0 then
      poke (v + 8) n
      poke (v + 16) p
  return v
/-- Its room goes back. -/
def dropWords (v : USize) : BaseIO Unit := do
  Gc.drop (← peek (v + 16))
  for i in [0, 8, 16, 24] do poke (v + i) 0
/-- Free the sleeping blocks of the objects that ended: nothing tells their end. All sleeping blocks are looked at: done when there are twice as many as were
left the last time, so that the blocks put to sleep since then share the price, and at a collection (`sweepNow`). It is never inside another one: what the
blocks give back waits in `lateRefs`, so that nothing ends here. -/
def sweepSleepers : BaseIO Unit := do
  let mut gone := #[]
  let mut found := 0
  let places ← tableOp 0 4 0 0
  let mut i ← tableOp 0 3 0 0
  while i < places do
    let key ← tableOp 0 5 i 0
    let p ← tableOp 0 6 i 0
    i ← tableOp 0 3 (i + 1) 0
    if ← asleep p then
      found := found + 1
      if !(← stillThere key) then gone := gone.push key
  if Gc.gcCheck then if found != (← numAsleep.get) then
    discard <| (IO.eprintln s!"gc: {found} sleeping blocks are in the table, {← numAsleep.get} were counted").toBaseIO
    discard <| (IO.Process.forceExit 99 : IO Unit).toBaseIO
  for key in gone do
    let p ← mirrorAt key
    discard <| table 0 2 key 0
    endSleeper p
  let left ← numAsleep.get
  sweptAt.set left
  sleepLimit.set (max 20000 (2 * left))
/-- The same for a collection: a full one, or when a quarter of them are new. Those left by the last time may have ended since: a program that lets go of
what it got from C makes no new ones. -/
def sweepNow : BaseIO Unit := do
  let n ← sweptAt.get
  let now ← numAsleep.get
  if ← (if now > n + n / 4 then pure true else if now == 0 then pure false else (·.isNone) <$> Gc.grownUp.get) then sweepSleepers
/-- Block for a value of this key: the one that it had, if it sleeps. -/
def blockFor (key ty size : USize) : BaseIO USize := do
  let p ← if key == 0 then pure 0 else mirrorAt key
  if p == 0 then return ← newBlock ty size
  if !(← asleep p) then return ← newBlock ty size
  if !(← ownsSleeper (key &&& ~~~7)) || (← roomOf p) < size then
    -- it was the one of an object that ended, whose place this one has: `mirrorSet` will free it
    return ← newBlock ty size
  numAsleep.modify (· - 1)
  let w ← peek (workAt p)
  if w &&& fullBit != 0 then
    emptySleeper p w
    wipe p (← roomOf p)
  poke (workAt p) 0
  poke (extraAt p) 0
  let old ← tyOf p
  if old != ty then
    incRef ty
    poke (p + 8) ty
    typeBack old
  return p
-- The class of an instance stands in its value, which `__class__` changes in place: what C gets again must be that very value. A sleeping block
-- remembers where it was (`extraAt`) and how it began (bits 8 to 23 of `workAt`); it may have ended, and something else have its place.
@[extern c inline "((*(size_t*)#1) >> 40 & 0xffff00)"] private opaque shapePrim (a : USize) : BaseIO USize
@[noinline] def shapeAt (a : USize) : BaseIO USize := shapePrim a
@[extern c inline "({ size_t* o_ = (size_t*)#1; lean_object* r_ = lean_box(0); if (#1 && #1 % 8 == 0 && mi_is_in_heap_region(o_) && (o_[0] >> 40 & 0xffff00) == #2 && (uint32_t)o_[0]) { \
  size_t n_ = o_[0] >> 48 & 255; for (size_t i_ = 1; i_ <= n_; i_++) if (o_[i_] == #3) { lean_inc((lean_object*)o_); r_ = lean_alloc_ctor(1, 1, 0); lean_ctor_set(r_, 0, (lean_object*)o_); break; } } r_; })"]
private opaque instPrim (a shape cell : USize) : BaseIO (Option Value)
@[noinline] def instAt (a shape cell : USize) : BaseIO (Option Value) := instPrim a shape cell
/-- What `rouse` needs to make the value again from its cell and its type, 0 if they are not enough. -/
def sleepKind : Value → USize
  | .list _ => 1 | .dict _ => 2 | .set _ => 3 | .fset _ => 4 | .bytearray _ => 5 | .mview _ => 6 | .func _ => 7 | .module _ => 8 | .obj _ _ .unbound => 9
  | .prop _ => 10 | .staticm _ => 11 | .classm _ => 12 | .desc g _ => if g then 13 else 14 | .bi _ k _ => 16 + k.toUSize | _ => 0
/-- Has this value a cell of its own that stands for it? Types stay by themselves as long as their class. -/
def hasCell : Value → Bool
  | .str _ | .wide _ | .bytes _ | .tuple _ | .cls _ | .unbound | .dummy | .none | .bool _ | .int _ | .float _ | .complex .. | .ellipsis | .notImpl | .slice .. | .range ..
  | .meth .. | .owned .. | .mproxy _ | .dview .. | .super .. => false
  | _ => true

/-- Functions and descriptors of functions: what calls one often keeps its address without a reference, as long as the object lives, and reads its
fields itself (the dispatcher of numba does). Its block sleeps with them. -/
def staysFull : Value → Bool | .bi .. | .desc .. => true | _ => false
/-- Does the block of this object stay where it is as long as a value of Lean has the object? -/
def staysAt (q : USize) : BaseIO Bool := do
  if neg32 (← peek q) then return true
  let fl ← flagsOf (← tyOf q)
  if fl &&& fType != 0 || fl &&& fMirror == 0 then return true
  if ← isGuest q then return true
  let w ← peek (wordAt q)
  if w == 0 then return false
  return hasCell (← getV w)
/-- A block of this kind goes to sleep: a reference of its own to what stands at 24 and 32 and may end, taken before the block gives its own back. -/
@[noinline] def keepFull (p : USize) : BaseIO USize := do
  let mut bits := fullBit
  let q ← peek (p + 24)
  if q != 0 then if !(← staysAt q) then
    incRef q
    bits := bits ||| held24
  let q ← peek (p + 32)
  if q != 0 then if !(← staysAt q) then
    incRef q
    bits := bits ||| held32
  return bits

/-- Place of a value that has one object for ever in CPython 3.12, whatever C code does with its count: the empty tuple, text and bytes, and
those of one character below 256 (mypyc gives back the empty tuple more often than it takes it). -/
def lasting (v : Value) : Option Nat := match v with
  | .tuple a => if a.isEmpty then some 0 else none
  | .bytes b => if b.size == 0 then some 1 else if b.size == 1 then some (2 + b[0]!.toNat) else none
  | .str s | .wide s =>
    if h : s.utf8ByteSize = 0 then some 258
    else if s.utf8ByteSize == 1 then some (259 + (s.getUTF8Byte 0 (by simp [String.Pos.Raw.lt_iff]; omega)).toNat)
    else if s.utf8ByteSize ≤ 2 && s.length == 1 && s.front.toNat < 256 then some (259 + s.front.toNat) else none
  | _ => none
/-- Their blocks, once made. -/
initialize lastings : Cell (Array USize) ← mkCell #[]

-- `id()` of a class is the address of its block, for programs that give it to C as a number. The question only reserves the place, that `typeC` fills:
-- the types that C knows stay for ever, and most programs that ask have no C.
/-- Reserved places by the address of the cell of the class, and the other way (with 1 more for a built-in class, which never ends). -/
initialize reserved : Cell (Std.HashMap USize USize) ← mkCell {}
initialize owners : Cell (Std.HashMap USize USize) ← mkCell {}
def unplace (r : USize) : BaseIO Unit := do
  if (← reserved.get).isEmpty then return
  if let some p := (← reserved.get)[r]? then
    reserved.modify (·.erase r)
    owners.modify (·.erase p)
/-- Symbol of a built-in class, or "". -/
def symName (r : U) : BaseIO String := do
  if let some s := (← symbolOf.get)[r.raw]? then return s
  let d ← rdCls r
  if !d.builtin then return ""
  return ((typeInfos.get)[d.module ++ "." ++ (if d.qual.isEmpty then d.name else d.qual)]?.map (·.sym)).getD ""
initialize reservedMax : Cell Nat ← mkCell 1024
/-- Free the places of classes that ended: nothing tells their end. -/
def sweepPlaces : BaseIO Unit := do
  for (p, r) in (← owners.get).toArray do
    if r &&& 1 == 0 then if !(← andAlso (← inHeap r) (ownsSleeper r)) then
      unplace r
      cfree (p - prefixSize)
  reservedMax.set (max 1024 (2 * (← reserved.get).size))
/-- Behind the type of a class stand the `PyMemberDef` of the `__slots__` that it adds, `Py_SIZE` of them: at the size that its metaclass gives. -/
def membersSize (d : ClassData) : USize := if d.members.isEmpty then 0 else (d.members.usize + 1) * 40
def classPlace (r : U) : BaseIO USize := do
  let p ← mirrorGet r.raw
  if p != 0 then return p
  -- it may be that of a class that ended, whose cell was at the same place
  if let some p := (← reserved.get)[r.raw]? then
    if (← owners.get)[p]?.getD 0 &&& 1 == 0 then markCell r.raw 4 0
    return p
  let d ← rdCls r
  let own ← match ← symName r with | "" => pure 0 | s => symAddr s
  let p ← if own != 0 then pure own else do
    -- a metaclass written in C has more fields, and so have those made from it, that C may not know yet: `typeC` must find the room, or `id()` would change
    let mut size := htSize
    if let .cls m := d.mcls then for k in (← rdCls m).mro do
      if let .cls k := k then
        let t ← mirrorGet k.raw
        if t != 0 then size := max size (← peek (t + Off.ty.tp_basicsize))
    let p ← blockOwn (size + membersSize d)
    poke p immortal
    poke (p + 8) (← symAddr "PyType_Type")
    pure p
  if (← reserved.get).size ≥ (← reservedMax.get) then sweepPlaces
  if !d.builtin then markCell r.raw 4 0
  reserved.modify (·.insert r.raw p)
  owners.modify (·.insert p (r.raw + (if d.builtin then 1 else 0)))
  return p
initialize blockPlace.set fun v => match v with
  | .cls r => classPlace r
  | .none => return noneC
  | .bool b => return if b then trueP () else falseP ()
  | .ellipsis => return ellipsisP ()
  | .notImpl => return notImplP ()
  | _ => return 0
/-- The class whose place is at this address, if it lives. -/
def classAtPlace (p : USize) : BaseIO (Option U) := do
  let some r := (← owners.get)[p]? | return none
  if r &&& 1 != 0 then return some (← revive (r - 1))
  if !(← inHeap r) then return none
  if !(← ownsSleeper r) then return none
  return some (← revive r)
initialize classAt.set classAtPlace

/-- Bind a block that had no value to one. -/
def setWord (p : USize) (v : Value) : BaseIO Unit := do
  let key ← keyOf v
  poke (wordAt p) (← ownV v)
  if key != 0 then
    poke (keyAt p) key
    mirrorSet key p

mutual
/-- New reference to a value. -/
partial def toC (v : Value) : BaseIO USize := do
  match v with
  | .none => return noneC
  | .unbound => return 0
  | .bool b => return if b then trueP () else falseP ()
  | .ellipsis => return ellipsisP ()
  | .notImpl => return notImplP ()
  | .int n => if oneInt n then return ← newInt n else return ← number v
  | .float _ => return ← number v
  | .cls _ =>
    let p ← typeC v
    incRef p
    return p
  | .obj _ _ (.owned ..) =>
    let p ← nativeOf v
    if p != 0 then
      incRef p
      return p
  | .str s | .wide s => if s.utf8ByteSize ≤ 2 then
    if let some i := lasting v then return ← lastingOf v i
  | .bytes b => if b.size ≤ 1 then return ← lastingOf v ((lasting v).getD 0)
  | .tuple a => if a.isEmpty then return ← lastingOf v 0
  | _ => pure ()
  let key ← keyOf v
  if key != 0 then
    let p ← mirrorGet key
    if p != 0 then
      incRef p
      return p
  mirror v key
where
  /-- One block for a number too, as long as C has it. -/
  number (v : Value) : BaseIO USize := do
    let key ← v.raw
    let p ← mirrorGet key
    if p != 0 then
      incRef p
      return p
    let p ← match v with | .int n => newInt n | .float x => newFloat x | _ => return 0
    setWord p v
    return p

/-- What the block of another value refers to. Nested without end, the blocks would not fit the stack: the last ones lack what is in them, as a tuple
that C has yet to fill (`items`). Code that calls itself for each level ends before. -/
partial def partC (v : Value) : BaseIO USize := do if ← stackOut () then return 0 else toC v

/-- The block of a value that never ends, at its place. -/
partial def lastingOf (v : Value) (i : Nat) : BaseIO USize := do
  if let some p := (← lastings.get)[i]? then if p != 0 then return p
  let p ← mirror v 0
  poke p immortal
  lastings.modify fun a => (if a.isEmpty then Array.replicate 515 0 else a).set! i p
  return p

/-- Keep the block of a long list or tuple after the call it was made for: a loop that hands the same list to C would copy it each time. -/
partial def keepBig (p : USize) (n : Nat) : BaseIO Unit := do
  if n < 512 || n > keptItems then return
  incRef p
  let mut ks := (← kept.get).push (p, n)
  while ks.size > 8 || ks.foldl (fun t k => t + k.2) 0 > keptItems do
    lateRefs.modify (·.push ks[0]!.1)
    ks := ks.extract 1 ks.size
  kept.set ks

/-- Make the mirror of a value. -/
partial def mirror (v : Value) (key : USize) : BaseIO USize := do
  let ty ← typeC (← typeOfM v)
  let basic ← peek (ty + Off.ty.tp_basicsize)
  let pay := v.prim
  let str := match pay with | .str s | .wide s => strShape s | _ => (1, 0, true)
  let size := match pay with
    | .str _ | .wide _ => strBlockSize str.1 str.2.1 str.2.2
    | .bytes b => bytesSize + b.usize
    | .int n => Off.long.ob_digit + (max 1 (digitsOf n.natAbs).size).toUSize * 4
    | .tuple a => Off.tuple.ob_item + a.usize * 8
    -- see `cellSeen`
    | .opq _ => 48
    | _ => 16
  let p ← blockFor key ty (max basic size)
  poke (wordAt p) (← ownV v)
  -- known before its items are made, which may refer to it
  if key != 0 then
    poke (keyAt p) key
    mirrorSet key p
  match pay with
  | .str s | .wide s => fillStr p s str.1 str.2.1 str.2.2
  | .bytes b =>
    poke (p + Off.var.ob_size) b.usize
    poke (p + Off.bytes.ob_shash) (0 - 1)
    widePages p size
    putBytes (p + Off.bytes.ob_sval) b
  | .int n => fillInt p n
  | .float x => pokeF (p + Off.float.ob_fval) x
  | .complex a b => pokeF (p + Off.complex.cval) a; pokeF (p + Off.complex.cval + 8) b
  | .tuple a =>
    poke (p + Off.var.ob_size) a.usize
    let mut q := p + Off.tuple.ob_item
    for x in a do poke q (← partC x); q := q + 8
    keepBig p a.size
  | .list r =>
    let a ← rdList r
    listOut (← addNode p r 0) a
    keepBig p a.size
  | .dict r => followSize p v r Off.dict.ma_used; poke (p + Off.dict.ma_used) (← rdDict r).live.toUSize
  | .bytearray r =>
    -- C may read it at once
    let n ← addNode p r 2
    if (← walkOne n) != 0 then
      let c := r.ref ByteArray
      c.set (roomy (← c.get))
      discard <| walkOne n
  | .set r | .fset r =>
    if pay matches .set _ then followSize p v r Off.set.used
    poke (p + Off.set.used) (← rdSet r).used.toUSize
  | .dview _ r => poke (p + 16) (← toC (.dict r))
  | .mproxy m => poke (p + 16) (← partC m)
  | .slice a b c => poke (p + Off.slice.start) (← partC a); poke (p + Off.slice.stop) (← partC b); poke (p + Off.slice.step) (← partC c)
  | .meth s f _ => if !cBound f then poke (p + Off.meth.im_func) (← partC (boundFn f)); poke (p + Off.meth.im_self) (← partC s)
  | .exc r => fillExc p r
  | _ => pure ()
  fillMore v pay p
  return p

/-- The fields of an exception that C code reads directly. -/
partial def fillExc (p : USize) (r : U) : BaseIO Unit := do
  let d ← rdExc r
  let opt (o : USize) (v : Value) : BaseIO Unit := do
    let old ← peek (p + o)
    poke (p + o) (← if v matches .none | .unbound then pure 0 else partC v)
    decRef? old
  opt Off.exc.args (.tuple d.args)
  opt Off.exc.traceback d.tb
  opt Off.exc.context d.context
  opt Off.exc.cause d.cause
  poke8 (p + Off.exc.suppress_context) (if d.suppress then 1 else 0)
  -- what follows depends on the class: Cython reads the value of a `StopIteration` there
  let ty ← tyOf p
  if (← peek (ty + Off.ty.tp_basicsize)) ≥ 80 && (← flagsOf ty) &&& (fMirror ||| fAttrs) == fMirror then
    let stop ← typeC (excT "StopIteration")
    let leave ← typeC (excT "SystemExit")
    let mut b := ty
    while b != 0 && b != stop && b != leave do b ← peek (b + Off.ty.tp_base)
    let first := d.args[0]?.getD .none
    let more := if b == 0 then none
      else if b == stop then some ((d.fields.getStr? "value").getD first)
      else some ((d.fields.getStr? "code").getD (if d.args.size > 1 then .tuple d.args else first))
    if let some v := more then
      let q ← toC v
      poke (p + Off.excGroup.msg) q
      let e ← extraOf p
      let old := (← e.get).lent[(Off.excGroup.msg).toUInt64]?
      e.modify fun e => { e with lent := e.lent.insert (Off.excGroup.msg).toUInt64 q }
      decRef? (old.getD 0)

/-- Follow the object that the cell `r` holds the value of. -/
partial def addNode (p : USize) (r : U) (kind : USize) (room : USize := 0) : BaseIO USize := do
  let n ← calloc 120
  poke (n + 16) p
  poke (n + 48) room
  poke (n + 56) r.raw
  poke (n + 64) kind
  if kind == 1 then sizeNodes.set true
  if kind == 2 then
    let h ← syncHead.get
    poke n h
    if h != 0 then poke (h + 8) n
    syncHead.set n
  else
    if kind == 1 && room == Off.dict.ma_used then poke (p + Off.dict.ma_version_tag) (← dictTag r.raw)
    poke (n + 72) (← nodesOf r.raw)
    discard <| table 0 1 (r.raw + 3) n
    markCell r.raw (if kind == 0 then 3 else 2) 0
  discard <| table 0 1 (p + 1) n
  return n

/-- Follow the dict or set `r` in the block of `v`, which is the dict or set itself or an instance of a subclass. -/
partial def followSize (p : USize) (v : Value) (r : U) (room : USize) : BaseIO Unit := do
  match v with
  | .dict _ | .set _ =>
    if room == Off.dict.ma_used then poke (p + Off.dict.ma_version_tag) (← dictTag r.raw)
    markCell r.raw 2 0
  | _ => discard <| addNode p r 1 room

/-- Write the items of a list into its block. As in `list_resize`, they stay where they are as long as there is room and at least half of it is used: C code
may have kept the address (`ob_item`), which only a change of size could move. -/
partial def listOut (n : USize) (a : Array Value) : BaseIO Unit := do
  let p ← peek (n + 16)
  let oldW ← peek (n + 24)
  let old ← if oldW == 0 then pure #[] else getArr oldW
  let oldItems ← peek (p + Off.list.ob_item)
  let oldSize ← peek (n + 40)
  let items ← calloc ((a.usize + 1) * 8)
  let mut i : USize := 0
  let many ← crowd.modifyGet fun c => (c, c || a.size > 1000)
  for x in a do
    let same ← match old[i.toNat]? with | some y => (·.1) <$> sameObj x y | none => pure false
    if same && i < oldSize then
      let q ← peek (oldItems + i * 8)
      incRef q
      poke (items + i * 8) q
    else poke (items + i * 8) (← partC x)
    i := i + 1
  crowd.set many
  let size := a.usize
  let cap ← if oldItems == 0 then pure 0 else peek (p + Off.list.allocated)
  -- the end of an object may run code: not in the middle of this
  for j in [0:oldSize.toNat] do
    let q ← peek (oldItems + j.toUSize * 8)
    if q != 0 then lateRefs.modify (·.push q)
  if size ≤ cap && (cap >>> 1) ≤ size then memcpy oldItems items (size * 8)
  else
    let cap := if size > cap && cap != 0 then (size + (size >>> 3) + 6) &&& (0 - 4) else size
    let its ← calloc ((cap + 1) * 8)
    memcpy its items (size * 8)
    poke (p + Off.list.ob_item) its
    poke (p + Off.list.allocated) cap
    cfree oldItems
  poke (p + Off.var.ob_size) size
  poke (n + 24) (← ownPrim a)
  let oldSnap ← peek (n + 32)
  poke (n + 32) items
  poke (n + 40) size
  noteItems n 0
  poke (n + 48) (size + 1)
  cfree oldSnap
  dropWord oldW

/-- Borrowed reference to the type of a class, which stays for ever. -/
partial def typeC (c : Value) : BaseIO USize := do
  let .cls r := c | return 0
  let p ← mirrorGet r.raw
  if p != 0 then return p
  let d ← rdCls r
  let info := if d.builtin then (typeInfos.get)[d.module ++ "." ++ (if d.qual.isEmpty then d.name else d.qual)]? else none
  let symName := ((← symbolOf.get)[r.raw]?).getD ((info.map (·.sym)).getD "")
  let own ← if symName.isEmpty then pure 0 else symAddr symName
  let told := ((← reserved.get)[r.raw]?).getD 0
  -- a metaclass written in C has more fields
  let mt ← typeOfM c
  let mtSize ← if own != 0 || (isCls mt typeT) then pure htSize else pure (max htSize (← peek ((← typeC mt) + Off.ty.tp_basicsize)))
  let room := mtSize + membersSize d
  -- it ends with its class
  let ours := own == 0 && !d.builtin && !d.native
  let p ← if own != 0 then pure own else if told != 0 then if (← roomOf told) ≥ room then pure told else blockOwn room else blockOwn room
  unplace r.raw
  if told != 0 && told != p then cfree (told - prefixSize)
  -- asked before the block is known, which would answer; and asked of `type`: the function for attributes of a metaclass
  -- written in C would ask for the block
  let get (n : String) : BaseIO Int := do
    let .cls tr := typeT | return 0
    let some g := (← rdDict (← rdCls tr).ns).getStr? n | return 0
    match ← (bind g c mt).toBaseIO with | .ok (.int n) => return n | _ => return 0
  let old ← asking.get
  asking.set true
  let mut fl : Nat := (← get "__flags__").toNat
  let basicsize ← get "__basicsize__"
  let (dictoff, weakoff) := (← get "__dictoffset__", ← get "__weakrefoffset__")
  asking.set old
  poke p (if ours then 1 else immortal)
  mirrorSet r.raw p
  poke (p + Off.ty.tp_cache) (← ownV c)
  poke (p + Off.ty.tp_name) (← cdup (← match info with | some i => pure i.tpName | none => tpName c))
  let mtP ← typeC mt
  incRef mtP
  poke (p + 8) mtP
  let bases ← d.bases.mapM typeC
  let base := bases[0]?.getD 0
  -- the first base that adds to the layout
  let base ← bases.foldlM (init := base) fun b x => return if (← peek (x + Off.ty.tp_basicsize)) > (← peek (b + Off.ty.tp_basicsize)) then x else b
  match info with
  | some i =>
    fl := i.flags
    poke (p + Off.ty.tp_basicsize) i.basic.toUSize
    poke (p + Off.ty.tp_itemsize) i.item.toUSize
    poke (p + Off.ty.tp_vectorcall_offset) i.vector.toUSize
  | none =>
    let b ← if base == 0 then pure 16 else peek (base + Off.ty.tp_basicsize)
    -- `basicsize` does not count the base when that is a class of the table (an exception, `deque`), which says nothing while `asking`
    let size := b + 8 * d.members.usize
    poke (p + Off.ty.tp_basicsize) (if d.inC then size else max size basicsize.toNat.toUSize)
    poke (p + Off.var.ob_size) d.members.usize
    let mut q := p + mtSize
    for h : i in [0:d.members.size] do
      poke q (← cdup d.members[i])
      -- `Py_T_OBJECT_EX`
      poke32 (q + 8) 16
      poke (q + 16) (b + 8 * i.toUSize)
      q := q + 40
    poke (p + Off.ty.tp_itemsize) (← if base == 0 then pure 0 else peek (base + Off.ty.tp_itemsize))
    if !d.builtin && !d.inC then
      if dictoff < 0 then poke (p + Off.ty.tp_dictoffset) (Ffi.usz dictoff)
      if weakoff < 0 then poke (p + Off.ty.tp_weaklistoffset) (Ffi.usz weakoff)
  -- instances of classes are types, whose value is elsewhere
  let isMeta := (fl.toUSize ||| (← if base == 0 then pure 0 else flagsOf base)) &&& fType != 0
  -- ready, with the version it already has
  poke32 (p + Off.ty.tp_version_tag) (← rdCls r).vtag.toUInt32
  poke (p + Off.ty.tp_flags) (((fl ||| 0x1000).toUSize &&& ~~~0x80000) ||| (if (← rdCls r).vtag != 0 then 0x80000 else 0) ||| (if isMeta then 0 else fMirror) ||| (if ours then fOurs else 0))
  if base != 0 then incRef base
  poke (p + Off.ty.tp_base) base
  poke (p + Off.ty.tp_dealloc) (← symAddr "PyLean_dealloc")
  poke (p + Off.ty.tp_free) (← symAddr (if fl &&& 0x4000 != 0 then "PyObject_GC_Del" else "PyObject_Free"))
  -- C types with this base call them
  if fl &&& 0x4000 != 0 then
    poke (p + Off.ty.tp_traverse) (← symAddr "PyLean_noTraverse")
    poke (p + Off.ty.tp_clear) (← symAddr "PyLean_noClear")
  poke (p + Off.ty.tp_bases) (← toC (.tuple d.bases))
  poke (p + Off.ty.tp_mro) (← toC (.tuple d.mro))
  poke (p + Off.ty.tp_dict) (← toC (.dict d.ns))
  (← fillType.get) c p
  if ours then
    let g ← mkRef p (← mkU ())
    modCls r ({ · with cref := some g })
  return p
end

-- ============================================================
-- From C to Lean
-- ============================================================

/-- The class of a type. -/
partial def clsOf (ty : USize) : M Value := .of do
  let w ← peek (ty + Off.ty.tp_cache)
  if w != 0 then return .ok (← getV w) else (fresh ty).run
where
  fresh (ty : USize) : M Value := do
    if let some r := ← classAtPlace ty then
      discard <| typeC (.cls r)
      return .cls r
    -- C code handles objects of a type before `PyType_Ready`, which will fill this class
    let mt ← tyOf ty
    let mcls ← if mt == 0 then pure Value.unbound else clsOf mt
    let r ← mkU ({
      name := ((← cstr (← peek (ty + Off.ty.tp_name))).splitOn ".").getLast!, module := "builtins"
      bases := #[objectT], mro := #[], ns := ← mkU { Dict.empty with fwd := some Dict.ofClass }, native := true, hasDel := true
      mcls := if isCls mcls typeT then .unbound else mcls } : ClassData)
    modCls r ({ · with mro := #[.cls r, objectT] })
    clsGrew
    mirrorSet r.raw ty
    poke (ty + Off.ty.tp_cache) (← ownV (.cls r))
    return .cls r

-- The end of the type of a class written in Python (`fOurs`): the class holds its type (`cref`), and the type the class (`tp_cache`), so that only the
-- collector ends them. It empties the class first; objects of C that go with it still have the type, whose functions run then.
/-- Has the collector emptied this cell? -/
@[extern c inline "((uint8_t)lean_is_scalar(((lean_ref_object*)#1)->m_value))"] private opaque emptiedPrim (r : USize) : BaseIO Bool
@[noinline] def emptied (r : USize) : BaseIO Bool := emptiedPrim r
/-- Does the class of this type live? -/
def typeLives (p : USize) : BaseIO Bool := do
  let .cls r ← getV (← peek (p + Off.ty.tp_cache)) | return true
  if ← emptied r.raw then return false
  return (← rdCls r).cref.isSome
/-- What stands for a class that was emptied, for the C code that still asks: its name, its bases, no attribute. -/
partial def husk (p : USize) : BaseIO Unit := do
  let .cls r ← getV (← peek (p + Off.ty.tp_cache)) | return
  if !(← emptied r.raw) then return
  let base ← peek (p + Off.ty.tp_base)
  if (← flagsOf base) &&& fOurs != 0 then husk base
  let .ok b@(.cls br) ← (clsOf base).toBaseIO | return
  let d ← rdCls br
  (r.ref ClassData).set { d with
    name := ((← cstr (← peek (p + Off.ty.tp_name))).splitOn ".").getLast!, qual := "", bases := #[b], mro := #[.cls r] ++ d.mro, ns := ← mkU Dict.empty
    mcls := .unbound, builtin := false, subs := #[], vtag := 0, guard := none, ext := none, cref := none }
/-- Position of the list of weak references in an object, 0 if C code does not see it. -/
def weakListAt (p : USize) : BaseIO USize := do
  let o ← peek ((← tyOf p) + Off.ty.tp_weaklistoffset)
  return if o == 0 || o.toNat ≥ 2 ^ 63 then 0 else p + o
/-- Where the attributes stand of an object without dictionary to which there are weak references: in the block that is its list of them,
not in the prefix, since C code may have made the object with its own `malloc`. 0 if there are none. -/
def weakAttrs (p ty : USize) : BaseIO USize := do
  if (← peek (ty + Off.ty.tp_dictoffset)) != 0 then return 0
  let q ← weakListAt p
  if q == 0 then return 0
  let w ← peek q
  return if w == 0 then 0 else w + 64

/-- Lean may have kept the number of this block, whose release C code does not expect: see `deallocC`. -/
@[inline] def seen (p : USize) : BaseIO Unit := do if !neg32 (← peek p) then poke (p - 40) 1

@[extern c inline "({ extern int memcmp(const void*, const void*, size_t); (uint8_t)(memcmp(lean_sarray_cptr(#1), (void*)#2, lean_sarray_size(#1)) != 0); })"]
private opaque otherBytes (b : @& ByteArray) (p : USize) : BaseIO Bool
@[extern c inline "({ extern int memcmp(const void*, const void*, size_t); (uint8_t)(memcmp(lean_string_cstr(#1), (void*)#2, lean_string_size(#1) - 1) != 0); })"]
private opaque otherText (s : @& String) (p : USize) : BaseIO Bool

@[extern c inline "({ extern char PyDictKeys_Type[], PyDictValues_Type[], PyDictItems_Type[]; char* t_ = (char*)#1; (uint8_t)(t_ == PyDictKeys_Type || t_ == PyDictValues_Type || t_ == PyDictItems_Type); })"]
private opaque viewOfPrim (ty : USize) : BaseIO Bool
/-- Is it the type of a view of a dict? Those hold the dict at 16. -/
def viewOf (ty : USize) : BaseIO Bool := viewOfPrim ty

/-- Has C changed the tuple, text or bytes that it made since they were read? -/
partial def refilled (p w : USize) : BaseIO Bool := do
  let a ← match (← getV w).prim with
    | .tuple a => pure a
    | .bytes b => return b.usize != (← peek (p + Off.var.ob_size)) || (← otherBytes b (p + Off.bytes.ob_sval))
    | .str s | .wide s =>
      if (← peek32 (p + Off.ascii.state)) &&& 0x60 == 0x60 then
        return s.utf8ByteSize.toUSize != (← peek (p + Off.ascii.length)) || (← otherText s (p + asciiSize))
      return (← readStr p) != s
    | _ => return false
  if a.usize != (← peek (p + Off.var.ob_size)) then return true
  let mut i : USize := 0
  for x in a do
    let q ← peek (p + Off.tuple.ob_item + i * 8)
    i := i + 1
    if !(← sameItem x q) then return true
  return false
where
  /-- Is `q` the block of `x`? -/
  sameItem (x : Value) (q : USize) : BaseIO Bool := do
    if q == 0 then return false
    match x with
    | .none => return q == noneC
    | .bool b => return q == (if b then trueP () else falseP ())
    | .int n => if (← tyOf q) == (← intTy) then return (← readInt q) == n else return false
    | .float f => if (← tyOf q) == (← floatTy) then return (← peekF (q + Off.float.ob_fval)).toBits == f.toBits else return false
    | .cls r => return (← mirrorGet r.raw) == q
    | .obj _ _ (.owned g _) => let d ← refData g; if d == 0 then return false else return (← peek d) == q
    | .ellipsis => return q == ellipsisP ()
    | .complex a b => if (← tyOf q) == (← typeC complexT) then return (← peekF (q + Off.complex.cval)).toBits == a.toBits && (← peekF (q + Off.complex.cval + 8)).toBits == b.toBits else return false
    | _ =>
      if ← apart q then if let some g ← guestAt q then
        if g.word == 0 then return false
        if (← sameObj (← getV g.word) x).1 then return !(← refilled q g.word) else return false
      let key ← keyOf x
      if key == 0 || (← peek (keyAt q)) == key then return true
      if (lasting x).isNone then return false
      let z ← toC x
      decRef z
      return z == q
/-- Forget the value of a block. -/
def unbindC (p : USize) : BaseIO Unit := do
  let w ← peek (wordAt p)
  let key ← peek (keyAt p)
  if key != 0 then if (← mirrorGet key) == p then discard <| table 0 2 key 0
  poke (keyAt p) 0
  poke (wordAt p) 0
  dropWord w

/-- Value of one of these objects, read each time. -/
@[noinline] private def runtimeValue (p ty : USize) : BaseIO Value := do
  if ty == (← strTy) then return mkText (← readStr p)
  if ty == (← intTy) then return .int (← readInt p)
  if ty == (← bytesTy) then return .bytes (← getBytes (p + Off.bytes.ob_sval) (← peek (p + Off.var.ob_size)))
  return .tuple #[]

mutual
/-- Value of a borrowed reference. -/
partial def fromC (p : USize) : M Value := .of do
  if p == 0 then return ← (raise "SystemError" "null argument to internal routine" : M Value).run
  let ty ← tyOf p
  let fl ← flagsOf ty
  if fl &&& fMirror != 0 then
    if ← apart p then if let some r ← apartValue p ty fl then return r
    let w ← peek (wordAt p)
    if w != 0 then
      -- C code that sees no other reference to a tuple, text or bytes of its own fills it again, as the iterators of dicts do
      if fl &&& (fTuple ||| fStr ||| fBytes) != 0 then
        let again ← if fl &&& fTuple != 0 then pure true else (· == 2) <$> peek (p - 40)
        if again then if ← refilled p w then
          unbindC p
          return ← (read p ty fl).run
      let v ← getV w
      -- C code may write the number of a block that it made, at any time
      if let .float x := v then if ty == (← floatTy) then
        let y ← peekF (p + Off.float.ob_fval)
        if y.toBits != x.toBits then
          unbindC p
          let v := Value.float y
          setWord p v
          return .ok v
      -- `abs` of Cython takes the sign off the block of a copy
      else if let .int n := v then if ty == (← intTy) then
        if ← renumbered p n then
          unbindC p
          let v := Value.int (← readInt p)
          if (← keyOf v) != 0 then setWord p v
          return .ok v
      else if let .complex a b := v then if fl &&& fPayload == 0 then
        let (x, y) := (← peekF (p + Off.complex.cval), ← peekF (p + Off.complex.cval + 8))
        if x.toBits != a.toBits || y.toBits != b.toBits then
          unbindC p
          let v := Value.complex x y
          setWord p v
          return .ok v
      return .ok v
    else if ty == (← intTy) then
      seen p
      let v := Value.int (← readInt p)
      if (← keyOf v) != 0 then setWord p v
      return .ok v
    else if ty == (← floatTy) then
      seen p
      let v := Value.float (← peekF (p + Off.float.ob_fval))
      setWord p v
      return .ok v
    else (read p ty fl).run
  else if fl &&& fType != 0 then
    if (← peek (p + Off.ty.tp_del)) != 0 then legacy p
    (clsOf p).run
  else (native p ty fl).run
where
  legacy (p : USize) : BaseIO Unit := do
    if let .ok (.cls r) ← (clsOf p).toBaseIO then
      if !(← legacyClasses.get).contains r.raw then if (← flagsOf p) &&& (fMirror ||| fType) != 0 then
        legacyClasses.modify (·.push r.raw)
        modCls r ({ · with hasDel := true })

/-- Value of an object without a prefix, or `none` for the others. The same one each time, as long as C code leaves the fields as they are. -/
@[noinline] partial def apartValue (p ty fl : USize) : BaseIO (Option (Res Value)) := do
  if inRuntime p then return some (.ok (← runtimeValue p ty))
  let some g ← guestAt p | return none
  if g.word != 0 then if !(← guestChanged p ty g.word) then return some (.ok (← getV g.word))
  let r ← (guestValue p ty fl).run
  if h : r.isErr then return some r else
  let w ← ownV (r.get (by simpa using h))
  guests.modify (·.insert p { g with word := w })
  dropWord g.word
  return some r
where
  guestChanged (p ty w : USize) : BaseIO Bool := do
    if ty == (← tupleTy) || ty == (← strTy) || ty == (← bytesTy) then refilled p w else
    match ← getV w with
    | .float f => return f.toBits != (← peekF (p + Off.float.ob_fval)).toBits
    | .int n => return n != (← readInt p)
    | .complex a b => return a.toBits != (← peekF (p + Off.complex.cval)).toBits || b.toBits != (← peekF (p + Off.complex.cval + 8)).toBits
    | _ => return true
  guestValue (p ty _fl : USize) : M Value := do
    if ty == (← strTy) then return mkText (← readStr p)
    if ty == (← intTy) then return .int (← readInt p)
    if ty == (← floatTy) then return .float (← peekF (p + Off.float.ob_fval))
    if ty == (← bytesTy) then return .bytes (← getBytes (p + Off.bytes.ob_sval) (← peek (p + Off.var.ob_size)))
    if ty == (← tupleTy) then return .tuple (← items (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size)))
    if ty == (← typeC complexT) then return .complex (← peekF (p + Off.complex.cval)) (← peekF (p + Off.complex.cval + 8))
    raise "NotImplementedError" s!"an object of type '{← clsName (← clsOf ty)}' in memory that PyObject_Malloc did not give"

/-- The value of a sleeping block whose address C had kept. -/
partial def rouse (p ty : USize) : M Value := do
  let key ← peek (keyAt p)
  let kind := (← peek (workAt p)) &&& 255
  if key == 0 then raise "SystemError" "C code uses an object to which it has no reference"
  let gone : M USize := raise "SystemError" "C code uses an object that has ended, to which it has no reference"
  let cell := key &&& ~~~7
  if !(← inHeap cell) then discard gone
  if !(← ownsSleeper cell) || (← mirrorAt key) != p then discard gone
  let r ← revive cell
  let v ← if let some v := ← instAt (← peek (extraAt p)) ((← peek (workAt p)) &&& 0xffff00) cell then pure v else match kind.toNat with
    | 0 => raise "SystemError" "C code uses an object to which it has no reference"
    | 1 => pure (Value.list r) | 2 => pure (.dict r) | 3 => pure (.set r) | 4 => pure (.fset r) | 5 => pure (.bytearray r) | 6 => pure (.mview r)
    | 7 => pure (.func r) | 8 => pure (.module r) | 9 => pure (.obj (← clsOf ty) r .unbound) | 10 => pure (.prop r) | 11 => pure (.staticm r)
    | 12 => pure (.classm r) | 13 => pure (.desc true r) | 14 => pure (.desc false r)
    | 16 => pure (.bi (← cstr (← peek (← peek (p + 16)))) 0 r)
    | k => do
      let some n := ((← fromC (← peek (p + 24))).prim).text? | badCall
      pure (.bi n (k - 16) r)
  -- the reference that kept the block goes when the call of C returns
  let q ← mirror v key
  lateRefs.modify (·.push q)
  return v

/-- First look at an object that C made and filled. -/
partial def read (p ty fl : USize) : M Value := .of do
  if ← asleep p then return ← (rouse p ty).run
  if ty == (← strTy) then return ← bind_ p (mkText (← readStr p))
  if ty == (← tupleTy) then
    let r ← (items (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size))).run
    if h : r.isErr then return r.fail h else return ← bind_ p (.tuple (r.get h))
  if ty == (← bytesTy) then return ← bind_ p (.bytes (← getBytes (p + Off.bytes.ob_sval) (← peek (p + Off.var.ob_size))))
  if ty == (← dictTy) then
    -- as `PyDict_New` left it: whatever puts an item in it asks for the value first
    let v ← mkDict Dict.empty
    setWord p v
    if let .dict r := v then markCell r.raw 2 0
    if (← peek (p + Off.dict.ma_version_tag)) == 0 then poke (p + Off.dict.ma_version_tag) (← nextDictTag)
    return .ok v
  (readOther p ty fl).run
where
  bind_ (p : USize) (v : Value) : BaseIO (Res Value) := do
    setWord p v
    poke (p - 40) 2
    return .ok v

partial def readOther (p ty fl : USize) : M Value := do
  if ty == cfuncTyP () then
    let v ← (← readBound.get) p
    setWord p v
    return v
  let c ← clsOf ty
  if ty == (← attrErr.get) then
    let one (o : USize) : M Value := do
      let q ← peek (p + o)
      if q == 0 then return .none else fromC q
    let .tuple args ← one Off.exc.args | raise "SystemError" "an AttributeError without arguments"
    let v ← mkExcF c args (Dict.ofStrs [("name", ← one Off.excAttr.name), ("obj", ← one Off.excAttr.obj)])
    -- the value has them now; what else stands there is that of `fillExc`
    for o in [Off.excAttr.name, Off.excAttr.obj] do
      let q ← peek (p + o)
      poke (p + o) 0
      if q != 0 then lateRefs.modify (·.push q)
    setWord p v
    return v
  if fl &&& (fList ||| fDict) != 0 then
    let r ← if fl &&& fList != 0 then mkU (#[] : Array Value) else mkU Dict.empty
    let pay := if fl &&& fList != 0 then Value.list r else .dict r
    let v ← if isCls c (typeOf pay) then pure pay else return Value.obj c (← newAttrs) pay
    -- known before its items are read, which may refer to it
    setWord p v
    if fl &&& fDict != 0 then followSize p v r Off.dict.ma_used
    else
      let n ← addNode p r 0
      -- `rdList` would look at the list, and give the node a word that this one replaces
      poke (n + 24) (← ownPrim (← (r.ref (Array Value)).get))
      listIn n
    return v
  let pay ← if fl &&& fTuple != 0 then pure (Value.tuple (← items (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size))))
    else if fl &&& fStr != 0 then pure (mkText (← readStr p))
    else if fl &&& fBytes != 0 then pure (Value.bytes (← getBytes (p + Off.bytes.ob_sval) (← peek (p + Off.var.ob_size))))
    else if fl &&& fInt != 0 then pure (Value.int (← readInt p))
    else if ← isSubclassRaw c floatT then pure (Value.float (← peekF (p + Off.float.ob_fval)))
    else if ← viewOf ty then
      -- mypyc makes these itself
      let d ← fromC (← peek (p + 16))
      let .dict r := d.prim | badCall
      pure (Value.dview ((if isCls c keysT then 0 else if isCls c valuesT then 1 else 2) + if d matches .obj .. then 4 else 0) r)
    -- `tp_alloc` of a class written in Python
    else if ← plainCls c then
      let v ← newObj c .unbound
      setWord p v
      return v
    else raise "SystemError" s!"a '{← clsName c}' object without a value"
  let v ← (← readMore.get) c p pay
  let v ← if !(← sameObj v pay).1 || isCls c (typeOf pay) then pure v else pure (Value.obj c (← newAttrs) pay)
  setWord p v
  if fl &&& (fTuple ||| fStr ||| fBytes) != 0 then poke (p - 40) 2
  return v

/-- What C changed in a list. -/
partial def listIn (n : USize) : M Unit := do
  let p ← peek (n + 16)
  let size ← peek (p + Off.var.ob_size)
  let its ← peek (p + Off.list.ob_item)
  let snap ← peek (n + 32)
  let k ← peek (n + 40)
  let .list r := (← getV (← peek (wordAt p))).prim | return
  -- the collector has emptied the list, which nobody will read, or Lean is changing it
  if (← peek (r.raw + 8)) == 1 then return
  let c := r.ref (Array Value)
  -- being looked at: the change of the cell below must not begin it again; C may change the list later
  markCell r.raw 0 1
  discard <| ringOp ringSeen 0 n
  -- items that were added, after others that did not change
  let more ← if size > k then (· == k) <$> sameItems n 0 k else pure false
  let old ← c.get
  let mut new : Array Value := #[]
  for i in [(if more then k.toNat else 0):size.toNat] do
    let x ← peek (its + i.toUSize * 8)
    if !more && i < old.size && i < k.toNat then if (← sameItems n i.toUSize (i.toUSize + 1)) != i.toUSize then new := new.push old[i]!; continue
    -- a list that C is still filling
    if x == 0 then return
    new := new.push (← fromC x)
  -- without the reference of the node, so that the items are added in place
  let w ← peek (n + 24)
  poke (n + 24) 0
  dropWord w
  if more then addTo c old new else c.set new
  poke (n + 24) (← ownPrim (← c.get))
  let room ← peek (n + 48)
  if size ≥ room then
    let room := size + size / 2 + 4
    let snap' ← calloc (room * 8)
    if k != 0 then memcpy snap' snap (k * 8)
    cfree snap
    poke (n + 32) snap'
    poke (n + 48) room
  let snap ← peek (n + 32)
  let from_ := if more then k else 0
  if size > from_ then memcpy (snap + from_ * 8) (its + from_ * 8) ((size - from_) * 8)
  poke (n + 40) size
  noteItems n from_

partial def items (q n : USize) : M (Array Value) := .of do
  -- C code may have put one in the other without end
  if ← stackLow then return ← (raise "RecursionError" "maximum recursion depth exceeded" : M (Array Value)).run
  (itemsFrom q n 0 (Array.mkEmpty n.toNat)).run
partial def itemsFrom (q n i : USize) (a : Array Value) : M (Array Value) := .of do
  if i ≥ n then return .ok a
  let x ← peek (q + i * 8)
  -- a tuple that C has yet to fill: whoever reads the item finds nothing
  if x == 0 then (itemsFrom q n (i + 1) (a.push .unbound)).run
  else
    let r ← (fromC x).run
    if h : r.isErr then return r.fail h else (itemsFrom q n (i + 1) (a.push (r.get h))).run

partial def addTo (c : Cell (Array Value)) (_ : Array Value) (new : Array Value) : BaseIO Unit := c.modify (· ++ new)

/-- The value of a built-in base in an instance that C code made and filled. -/
partial def nativeValue (p : USize) (c : Value) (fl : USize) : M Value := do
  if fl &&& (fStr ||| fBytes ||| fInt ||| fTuple) == 0 then
    if ← isSubclassRaw c floatT then return .float (← peekF (p + Off.float.ob_fval))
    if ← isSubclassRaw c complexT then return .complex (← peekF (p + Off.complex.cval)) (← peekF (p + Off.complex.cval + 8))
    return .unbound
  let v ← if fl &&& fStr != 0 then pure (mkText (← readStr p))
    else if fl &&& fBytes != 0 then pure (Value.bytes (← getBytes (p + Off.bytes.ob_sval) (← peek (p + Off.var.ob_size))))
    else if fl &&& fInt != 0 then pure (Value.int (← readInt p))
    else pure (Value.tuple (← items (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size))))
  -- a tuple that C is still filling is read again
  if let .tuple a := v then if a.any (· matches .unbound) then return v
  poke (wordAt p) (← ownV v)
  return v

/-- Proxy of an instance of a type with C code. -/
partial def native (p ty fl : USize) : M Value := .of do
  if fl &&& fPayload == 0 then
    let w ← peek (ty + Off.ty.tp_cache)
    let g ← table 1 0 p 0
    if g != 0 && w != 0 then
      let g ← reviveGuard g
      return .ok (.obj (← getV w) (← getU (← peek ((← refData g) + 8))) (.owned g .unbound))
  (nativeFirst p ty fl).run
partial def nativeFirst (p ty fl : USize) : M Value := do
  -- one that Lean made has a value, the others are objects of C
  if ty == capsuleTyP () then
    let w ← peek (wordAt p)
    if w != 0 then return ← getV w
  let c ← clsOf ty
  let pay ← if fl &&& fPayload == 0 then pure Value.unbound else do
    let w ← peek (wordAt p)
    if w == 0 then nativeValue p c fl else
      -- C code may write the number at any time
      match ← getV w with
      | .float _ => pure (Value.float (← peekF (p + Off.float.ob_fval)))
      | .complex .. => pure (Value.complex (← peekF (p + Off.complex.cval)) (← peekF (p + Off.complex.cval + 8)))
      | v => pure v
  let g ← table 1 0 p 0
  if g != 0 then
    let g ← reviveGuard g
    return .obj c (← getU (← peek ((← refData g) + 8))) (.owned g pay)
  let off ← peek (ty + Off.ty.tp_dictoffset)
  let attrs ← if fl &&& fAttrs != 0 then do
      let w ← peek (extraAt p)
      if w != 0 then getU w else
        let u ← newAttrs
        poke (extraAt p) (← ownU u)
        pure u
    else if off != 0 then do
      let q := p + (← dictAt p ty off)
      let d ← peek q
      if d == 0 then
        let u ← newAttrs
        poke q (← toC (.dict u))
        pure u
      else match (← fromC d).prim with
        | .dict u => pure u
        | _ => raise "SystemError" "the __dict__ of an object is not a dict"
    else if (← peek (ty + Off.ty.tp_weaklistoffset)) != 0 then do
      -- weak references know the object by them
      let w ← match ← weakAttrs p ty with | 0 => pure 0 | q => peek q
      if w != 0 then getU w else newAttrs
    else newAttrs
  incRef p
  return .obj c attrs (.owned (← mkRef p attrs) pay)

/-- Where the dict of an object stands: a negative offset counts from its end. -/
partial def dictAt (p ty off : USize) : BaseIO USize := do
  if off.toNat < 2 ^ 63 then return off
  let n ← peek (p + Off.var.ob_size)
  let n := if (← flagsOf ty) &&& fInt != 0 then n >>> 3 else n
  let n := if n.toNat ≥ 2 ^ 63 then 0 - n else n
  let size := (← peek (ty + Off.ty.tp_basicsize)) + n * (← peek (ty + Off.ty.tp_itemsize))
  return ((size + 7) &&& (0 - 8)) + off
end

/-- The text whose address stands for a name used again and again. -/
initialize interned : Cell (Std.HashMap String USize) ← mkCell {}
/-- The names of keyword arguments, for a `vectorcall`. In CPython the names of a call are interned, and C code looks for its own by
their address alone (orjson). -/
def namesC (kw : Kw) : BaseIO USize := do
  if kw.isEmpty then return 0
  let known ← interned.get
  let t ← quickNew (← tupleTy) (Off.tuple.ob_item + kw.usize * 8)
  poke (t + Off.var.ob_size) kw.usize
  let mut q := t + Off.tuple.ob_item
  for (n, _) in kw do
    poke q (← match known[(n : String)]? with
      | some p => do incRef p; pure p
      | none => toC (← argKey n))
    q := q + 8
  return t

/-- Is this a block that Lean has never looked at, and whose only reference is ours? Then its value can be made without binding the two. -/
@[extern c inline "({ size_t* p_ = (size_t*)#1; (uint8_t)(p_[0] == 1 && !(p_[-1] | p_[-2] | p_[-3] | p_[-4] | p_[-6])); })"] private opaque untouchedPrim (p : USize) : BaseIO Bool
/-- Are the `n` words at an address all other than 0? -/
@[extern c inline "({ size_t* q_ = (size_t*)#1; size_t i_ = 0; while (i_ < #2 && q_[i_]) i_++; (uint8_t)(i_ == #2); })"] private opaque filledPrim (q n : USize) : BaseIO Bool
/-- Value of a reference that is given to us. Rows of a table, and what C code returns in general, are new lists, tuples, texts and numbers that
nobody else has: their blocks end here, one after the other, and no table ever knows them. -/
partial def takeC (p : USize) : M Value := .of do
  -- an object that C made with `malloc`, as cffi does, has no prefix, and its type says so
  if p != 0 then if (← flagsOf (← tyOf p)) &&& fMirror != 0 then if ← untouchedPrim p then
    let ty ← tyOf p
    if ty == (← strTy) then
      if (← peek32 (p + Off.ascii.state)) &&& 0x60 == 0x60 then
        let s ← readStr p
        cfree (p - prefixSize)
        return .ok (mkText s)
    else if ty == (← bytesTy) then
      let b ← getBytes (p + Off.bytes.ob_sval) (← peek (p + Off.var.ob_size))
      cfree (p - prefixSize)
      return .ok (.bytes b)
    else if ty == (← intTy) then
      let n ← readInt p
      cfree (p - prefixSize)
      return .ok (.int n)
    else if ty == (← floatTy) then
      let x ← peekF (p + Off.float.ob_fval)
      cfree (p - prefixSize)
      return .ok (.float x)
    else if ty == (← tupleTy) then
      let n ← peek (p + Off.var.ob_size)
      if ← filledPrim (p + Off.tuple.ob_item) n then
        let r ← (each (p + Off.tuple.ob_item) n 0 (Array.mkEmpty n.toNat)).run
        if h : r.isErr then return r.fail h else
          cfree (p - prefixSize)
          return .ok (.tuple (r.get h))
    else if ty == (← dictTy) then
      cfree (p - prefixSize)
      return .ok (← mkDict Dict.empty)
    else if ty == (← listTy) then
      let n ← peek (p + Off.var.ob_size)
      let its ← peek (p + Off.list.ob_item)
      if ← filledPrim its n then
        let r ← (each its n 0 (Array.mkEmpty n.toNat)).run
        if h : r.isErr then return r.fail h else
          cfree its
          cfree (p - prefixSize)
          return .ok (.list (← mkU (r.get h)))
  let r ← (fromC p).run
  if r.isErr then return r
  decRef p
  return r
where
  each (q n i : USize) (a : Array Value) : M (Array Value) := .of do
    if i ≥ n then return .ok a
    if i == 0 then if ← stackLow then return ← (raise "RecursionError" "maximum recursion depth exceeded" : M (Array Value)).run
    let r ← (takeC (← peek (q + i * 8))).run
    if h : r.isErr then return r.fail h else (each q n (i + 1) (a.push (r.get h))).run

-- The exception being handled: `curExc` in Lean, `exc_info` of the thread in C (whose functions, and Cython's code, write there).
/-- Reference that `curExc` was last given for, or given as. -/
initialize handledP : Cell USize ← mkCell 0
/-- Topmost exception of `exc_info`, borrowed, or 0. -/
def handledAt : BaseIO USize := do go (← peek ((← tstate.get) + Off.ts.exc_info)) 1000
where
  go (item : USize) : Nat → BaseIO USize
  | 0 => return 0
  | n + 1 => do
    let p ← peek item
    if p != 0 && p != noneC then return p
    let prev ← peek (item + 8)
    if prev == 0 then return 0 else go prev n
def handledIn : M Unit := do
  let p ← handledAt
  if p != (← handledP.get) then
    handledP.set p
    curExc.set (← if p == 0 then pure .none else fromC p)
/-- Gives the reference that was in the place of the exception, with its lowest bit set, or 0 if nothing changed. -/
def handledOut : BaseIO USize := do
  let e ← curExc.get
  let old ← handledP.get
  let key ← keyOf e
  if old == 0 then if key == 0 then return 0
  if old != 0 && key != 0 then if (← mirrorGet key) == old || (← nativeOf e) == old then return 0
  let at_ ← peek ((← tstate.get) + Off.ts.exc_info)
  let p ← if key == 0 then pure 0 else toC e
  let was ← peek at_
  poke at_ p
  handledP.set (← handledAt)
  return was ||| 1
/-- The call that was given `put` as the exception being handled is over: `was`, from `handledOut`, returns to its place. The exception
does not outlive its `except` clause, then. -/
@[noinline] def handledBack (put was : USize) : BaseIO Unit := do
  let at_ ← peek ((← tstate.get) + Off.ts.exc_info)
  let was := was &&& ~~~1
  if (← peek at_) == put then
    poke at_ was
    handledP.set (← handledAt)
    if put != 0 then decRef put
  else if was != 0 then decRef was

/-- References kept for C code until its call returns: borrowed ones that nothing else keeps, and mirrors that C released while it may still
use what is inside, as it may in CPython when the object lives elsewhere (`s = PyBytes_AsString(o); Py_DECREF(o);`); greenlet looks this way at the frame of the thread.
Those that C released have their lowest bit set (`poolKeep`). -/
initialize pool : Cell (Array USize) ← mkCell #[]
/-- Where the last `poolSweep` of each call in progress began in `pool`, and the size of `pool` at which the next one is due there; the inner calls first. -/
initialize poolSwept : Cell (List (Nat × Nat)) ← mkCell []
/-- The block of an entry of `pool`. -/
@[inline] def poolBlock (q : USize) : USize := q &&& ~~~1
@[noinline] def poolAdd (p : USize) : BaseIO Unit := do
  pool.modify (·.push p)
  let low := (← poolLevel.get) - 1
  let n := (← pool.get).size
  -- a call that does not end, the loop of a server, keeps the last ones
  if n ≥ low + 4096 then
    let all ← pool.get
    pool.set (all.extract 0 low ++ all.extract (low + 2048) n)
    -- released for good: nothing comes back to the pool, which is still full
    let level ← poolLevel.get
    poolLevel.set 0
    for q in all.extract low (low + 2048) do decRef (poolBlock q)
    poolLevel.set level
/-- Has this Lean object other owners than the `mine` references of the one asking? -/
@[extern c inline "(uint8_t)(!(#1 & 1) && *(int32_t*)#1 != (int32_t)#2)"] private opaque sharedPrim (o mine : USize) : BaseIO UInt8
/-- Has something else than its block at `p` the value of this word, or its cell? A block with attributes owns those, which are the cell, and
so does the owner that keeps them for `__del__` (`newObj`). -/
def heldElse (p w key fl : USize) : BaseIO Bool := do
  if (← sharedPrim w 1) != 0 then return true
  let cell := key &&& ~~~7
  let mut mine : USize := 1
  if fl &&& fAttrs != 0 then if (← peek (extraAt p)) == cell then mine := mine + 1
  if let .obj _ _ (.owned g _) := ← getV w then if ← g.owns then mine := mine + 1
  return (← sharedPrim cell mine) != 0
/-- Is this the value of a frame that is over and that only this value has? `heldElse` cannot tell: the frame has the `Dict` that is its key among its own
variables. While it runs, or waits in a generator, in a stack that is not the current one or in a traceback, something else has the `Frame` or its variables. -/
@[extern c inline "({ lean_object* v_ = (lean_object*)#1; uint8_t r_ = 0; \
  if (v_ && !lean_is_scalar(v_) && (v_->m_rc == 1 || v_->m_rc == -1) && lean_ptr_tag(v_) == 21 && lean_ctor_num_objs(v_) == 3) { \
    lean_object *d_ = lean_ctor_get(v_, 1), *y_ = lean_ctor_get(v_, 2); \
    if ((d_->m_rc == 2 || d_->m_rc == -2) && !lean_is_scalar(y_) && (y_->m_rc == 1 || y_->m_rc == -1) && lean_ctor_num_objs(y_) == 1) { \
      lean_object* u_ = lean_ctor_get(y_, 0); \
      if (!lean_is_scalar(u_) && lean_ptr_tag(u_) == LeanRef && (u_->m_rc == 1 || u_->m_rc == -1)) { \
        lean_object* f_ = ((lean_ref_object*)u_)->m_value; \
        if (f_ && !lean_is_scalar(f_) && lean_ptr_tag(f_) == 0 && (f_->m_rc == 1 || f_->m_rc == -1)) { \
          lean_object* l_ = lean_ctor_get(f_, 0); r_ = !lean_is_scalar(l_) && lean_ptr_tag(l_) == LeanRef && (l_->m_rc == 1 || l_->m_rc == -1); } } } } \
  r_; })"]
private opaque frameOverPrim (w : USize) : BaseIO Bool
/-- `heldElse`, for a block of any type. -/
private def heldStill (p w key fl ty : USize) : BaseIO Bool := do
  if ty == frameTyP () then return !(← frameOverPrim w)
  heldElse p w key fl

/-- Is this a bound method? It has no cell, but it is known by its own address and nothing makes it again from its parts, so that its count says who has it.
Not inlined: the reference taken to look is given back before one counts. -/
@[noinline] private def isMeth (w : USize) : BaseIO Bool := return (← getV w) matches .meth ..
/-- Nothing has this object any more but `pool`, where it was put when C released it: in CPython it has ended. If in doubt, no. -/
private def poolDead (q : USize) : BaseIO Bool := do
  if q &&& 1 == 0 then return false
  let p := poolBlock q
  if (← peek p) != 1 then return false
  let ty ← tyOf p
  let fl ← flagsOf ty
  if fl &&& fMirror == 0 then return false
  let key ← peek (keyAt p)
  let w ← peek (wordAt p)
  if w == 0 || key == 0 then return false
  if fl &&& (fStr ||| fBytes ||| fTuple) == 0 then
    if ← isMeth w then return key == w && (← sharedPrim w 1) == 0
    -- for other values the key does not say who has them
    if !hasCell (← getV w) then return false
  return !(← heldStill p w key fl ty)
/-- Give back what is dead in `pool` from `low` on, at the next safe point (`lateRefs`): C code may be in the middle of anything. A call that does not end,
the loop of gevent's hub, would otherwise keep the last thousands of objects that it released, with all that they hold. -/
@[noinline] def poolSweep (low : Nat) : BaseIO Unit := do
  let mut a ← pool.modifyGet fun a => (a, #[])
  let mut gone := #[]
  let mut stay := low
  for i in [low:a.size] do
    let q := a[i]!
    if ← poolDead q then gone := gone.push (poolBlock q) else
      a := a.set! stay q
      stay := stay + 1
  pool.set (a.shrink stay)
  if !gone.isEmpty then lateRefs.modify (· ++ gone)
  -- what is looked at in vain is looked at again once as many have come, so that these share the price; `poolAdd` cuts at 4096
  let left := stay - low
  -- a call that left nothing to `poolDrop` may still be there
  poolSwept.modify fun s => (low, low + max (left + 16) (min (2 * left) 4000)) :: s.dropWhile (·.1 ≥ low)
/-- `poolAdd` for the last reference of C to an object that something else has too. -/
@[noinline] def poolKeep (p : USize) : BaseIO Unit := do
  poolAdd (p ||| 1)
  let low := (← poolLevel.get) - 1
  let n := (← pool.get).size
  if n ≥ low + 16 then
    let due := match ← poolSwept.get with | (from_, next) :: _ => from_ != low || n ≥ next | [] => true
    if due then poolSweep low

-- C code may leave a call for another one that waits elsewhere: greenlet copies the C stack away and puts another in its place, along
-- with fields of the thread's state. `datastack_top`, one of them, holds here the number of the stack; when it has changed, what Lean
-- keeps in global cells about the calls in progress is changed as well.

/-- What waits with a stack: the calls of Lean, `pool`, and the `context` of the thread's state. -/
structure Stack where
  calls : TState
  ctx : USize
instance : Nonempty Stack := ⟨⟨{}, 0⟩⟩
initialize stacks : Cell (Std.HashMap USize Stack) ← mkCell {}
/-- `pool`, `poolLevel` and `poolSwept` of a stack that waits. -/
structure Pool where
  refs : Array USize := #[]
  level : Nat := 0
  swept : List (Nat × Nat) := []
initialize pools : Cell (Std.HashMap USize Pool) ← mkCell {}
initialize stackCount : Cell USize ← mkCell 0
initialize
  let old ← otherFrames.get
  otherFrames.set do
    let mut out ← old
    for (_, s) in (← stacks.get).toList do if let some f := s.calls.frame then out := out.push (f, s.calls.pos)
    return out
/-- Number of the running stack, and the `context` of the thread's state as last seen. -/
initialize stackNo : Cell USize ← mkCell 0
initialize ctxP : Cell USize ← mkCell 0

/-- Size written in the false `_PyStackChunk` of a stack. -/
def stackMark : USize := 0x5AC000005AC
/-- The stack that runs now, once greenlet has said that it is its end. -/
initialize lastRun : Cell USize ← mkCell 0
/-- The stack `n` will not run again: what was kept to resume it goes, now or when it is left. -/
def dropStack (n : USize) : BaseIO Unit := do
  if n == (← stackNo.get) then
    lastRun.set n
    -- it runs a little longer, under the same number: a new one would never be freed
    poke ((← tstate.get) + Off.ts.datastack_top) n
  let p := (← pools.get)[n]?
  pools.modify (·.erase n)
  stacks.modify (·.erase n)
  if let some p := p then for q in p.refs do decRef (poolBlock q)

/-- Number of the stack that this state runs on; a new one gets a number. -/
def stackIn (t : USize) : BaseIO USize := do
  let n ← peek (t + Off.ts.datastack_top)
  if n != 0 then return n
  stackCount.modify (· + 1)
  let n ← stackCount.get
  poke (t + Off.ts.datastack_top) n
  -- greenlet frees this when the stack will not run again: `previous`, `size` (`stackMark`), `top`, then the number
  if (← peek (t + Off.ts.datastack_chunk)) == 0 then
    let c ← calloc 32
    poke (c + 8) stackMark
    poke (c + 24) n
    poke (t + Off.ts.datastack_chunk) c
  return n
/-- The stack that this state runs on becomes the current one. -/
def stackOf (t : USize) : BaseIO Unit := do
  let old ← stackNo.get
  let n ← if t == 0 then pure 0 else stackIn t
  if n != old then
    stackNo.set n
    let p ← pool.get
    let l ← poolLevel.get
    let s ← poolSwept.get
    let new := (← pools.get)[n]?.getD {}
    pool.set new.refs
    poolLevel.set new.level
    poolSwept.set new.swept
    pools.modify (·.erase n)
    if old != 0 && old == (← lastRun.get) then
      lastRun.set 0
      lateRefs.modify (· ++ p.map poolBlock)
    else if !p.isEmpty || l != 0 then pools.modify (·.insert old { refs := p, level := l, swept := s })
/-- Another stack than before, or another context. -/
@[noinline] def stackMoved (t : USize) : M Unit := do
  let n ← peek (t + Off.ts.datastack_top)
  let ctx ← peek (t + Off.ts.context)
  let mut known := some (← ctxP.get)
  if n != (← stackNo.get) then
    let s ← snapshot
    let old ← stackNo.get
    -- also one without a frame, such as that of a hub written in C, which its loop calls: taken for a new one when it comes back, it would
    -- begin where the other one stopped, one call deeper each time. `dropStack` takes it away with its greenlet.
    if old != (← lastRun.get) then
      let c ← ctxP.get
      stacks.modify (·.insert old ⟨s, c⟩)
    let new := (← stacks.get)[n]?
    stacks.modify (·.erase n)
    known := new.map (·.ctx)
    let c := match new with
      | some s => s.calls
      -- a new one begins where the other one stopped
      | none => { depth := s.depth, cdepth := s.cdepth }
    -- the rest is of the thread: a trace function that leaves its stack stays the one that runs
    restore { s with frame := c.frame, exc := c.exc, outer := c.outer, depth := c.depth, cdepth := c.cdepth, pos := c.pos, tbDone := c.tbDone, reprs := c.reprs
                     ctx := c.ctx, importing := c.importing, jump := c.jump, left := c.left, traceErr := c.traceErr, seen := c.seen }
    stackOf t
    handledP.set (← handledAt)
  if known != some ctx then
    curCtx.set (← if ctx == 0 then mkInst contextT ({} : Ctx) else fromC ctx)
    ctxSeen.set (← keyOf (← curCtx.get))
  else ctxSeen.set 0
  ctxP.set ctx
/-- `context` of the thread's state: like CPython, nothing as long as no variable was set outside of `Context.run`. -/
@[noinline] def ctxOut (key : USize) : BaseIO Unit := do
  let t ← tstate.get
  if t == 0 then return
  let v ← curCtx.get
  let old ← peek (t + Off.ts.context)
  let nothing ← match ← (do let c ← (← ctxData v).get; return c.vars.live == 0 && !c.entered : M Bool).toBaseIO with
    | .ok b => pure b
    | .error _ => pure true
  if old != 0 || !nothing then
    let same ← match nothing, ← (fromC old).toBaseIO with
      | false, _ => pure true
      | true, .ok o => pure ((← o.is v))
      | true, .error _ => pure false
    let p ← if same then toC v else pure 0
    poke (t + Off.ts.context) p
    ctxP.set p
    if old != 0 then lateRefs.modify (·.push old)
  ctxSeen.set key

/-- Before Lean reads a list that C may have changed: `r` is its cell. -/
def lookIn (r : USize) : BaseIO Unit := do
  markCell r 0 1
  let mut n ← nodesOf r
  while n != 0 do
    if (← peek (n + 64)) == 0 then
      discard <| ringOp ringSeen 0 n
      if ← listChanged n then
        -- the node lives as long as its object
        let p ← peek (n + 16)
        incRef p
        discard <| (listIn n).toBaseIO
        let next ← peek (n + 72)
        decRef p
        n := next
        continue
    n ← peek (n + 72)
/-- Look at the views made for C code, which may write into their `Py_buffer` before anybody else has them (`Capi/Buffer.lean`). -/
initialize viewsHook : Cell (BaseIO Unit) ← mkCell (pure ())
/-- Look at the lists that lost an item to C, which may end with it. 0 among them stands for `viewsHook`. -/
def lookNow : BaseIO Unit := do
  if (← lookSoon.get).size > 0 then
    let mut last := 0
    for r in ← lookSoon.modifyGet fun a => (a, #[]) do
      if r == 0 then (← viewsHook.get)
      else if r != last then if (← nodesOf r) != 0 then lookIn r
      last := r
/-- Blocks of the cells of closures: addresses only, a reference held here would be one that the collector cannot explain. -/
initialize cellsLent : Cell (Array USize) ← mkCell #[]
/-- In the block of a cell, after its fields: the value that `ob_ref` stands for, which is kept, and at the next words the address of the cell and the place
of the block in `cellsLent`. The value is another one as soon as its address is another one. -/
def cellSeen (p : USize) : USize := p + 24
def lendCell (p : USize) : BaseIO Unit := do
  poke (p + 40) (← cellsLent.modifyGet fun a => (a.usize, a.push p))
/-- The last one takes its place. -/
def forgetCell (p : USize) : BaseIO Unit := do
  let i ← peek (p + 40)
  let last := (← cellsLent.get).back?.getD 0
  if (← cellsLent.get)[i.toNat]? != some p then return
  cellsLent.modify fun a => (a.set! i.toNat last).pop
  poke (last + 40) i
/-- Before Lean writes into the cell of a closure that C knows: the object that its block keeps is released at the next safe point, and not when C runs next. -/
@[noinline] def cellOut (r : USize) : BaseIO Unit := do
  let cs ← cellsLent.get
  -- as in `syncOutAll`
  if cs.size > 16 then return
  for p in cs do
    if (← peek (cellSeen p + 8)) == r then
      match ← getV (← peek (cellSeen p)) with
      | .int _ | .float _ | .str _ | .wide _ | .bool _ | .none | .unbound => return
      | _ =>
        -- a reference that costs nothing to release: what matters is that C runs then (`between`)
        let d ← calloc 16
        if d != 0 then
          poke d noneC
          noteDead d
        return
/-- Is it the block of a dict or of a set, not of an instance of a subclass? -/
def sized (p : USize) : BaseIO Bool := do
  let ty ← tyOf p
  if ty == (← dictTy) then return true else return ty == (← setTy)
/-- Before Lean changes a container that C may read. -/
def lookOut (r : USize) : BaseIO Unit := do
  markCell r 0 2
  let p ← mirrorGet r
  if p != 0 then if ← sized p then
    if (← peek (sizesNode + 24)) == 0 then
      poke (sizesNode + 16) r
      poke (sizesNode + 24) p
      discard <| ringOp ringDirty 0 sizesNode
    else sizesDue.modify (·.push r)
    if !(← sizeNodes.get) then return
  let mut n ← nodesOf r
  if n == 0 then return ← cellOut r
  let mut list := false
  while n != 0 do
    discard <| ringOp ringDirty 0 n
    if (← peek (n + 64)) == 0 then list := true
    n ← peek (n + 72)
  -- C may have changed the list; not one that is being changed, which was looked at
  if list then if (← peek r) &&& ((1 : USize) <<< 48) != 0 then lookIn r
initialize lentIn.set lookIn
initialize lentOut.set lookOut

/-- Notice that C code went to another stack, or to another context. -/
@[inline] def moved : M Unit := do
  let t ← tstate.get
  if t != 0 then
    if (← peek (t + Off.ts.datastack_top)) != (← stackNo.get) then stackMoved t
    else if (← peek (t + Off.ts.context)) != (← ctxP.get) then stackMoved t
/-- Frame that runs, for C code: a stack on which nothing ran yet has none. -/
def frameNow : BaseIO (Option Frame) := do
  discard <| moved.toBaseIO
  curFrame.get
/-- Has `syncIn` nothing to do? The state of the thread, where it has its stack, its context and its exceptions; `None`; the beginning of the ring of
`ringSeen`; `stackNo`, `ctxP`, `handledP`, `lookSoon`, `syncHead`. The same questions as those of `moved`, `handledIn`, `lookNow`, without a reference to anything. -/
@[extern c inline "({ size_t* t_ = (size_t*)#1; uint8_t r_ = 0; \
  if (t_ && t_[#2 / 8] == lean_unbox_usize(((lean_ref_object*)#7)->m_value) && t_[#3 / 8] == lean_unbox_usize(((lean_ref_object*)#8)->m_value) \
      && ((size_t*)#6)[10] == #6 && lean_array_size(((lean_ref_object*)#10)->m_value) == 0 && lean_unbox_usize(((lean_ref_object*)#11)->m_value) == 0) { \
    size_t h_ = 0, *i_ = (size_t*)t_[#4 / 8]; for (int n_ = 0; i_ && n_ < 1000; n_++, i_ = (size_t*)i_[1]) if (i_[0] && i_[0] != #5) { h_ = i_[0]; break; } \
    r_ = h_ == lean_unbox_usize(((lean_ref_object*)#9)->m_value); } \
  r_; })"]
private opaque calmInPrim (t stack ctx exc none ring : USize) (stackNo ctxP handledP lookSoon syncHead : @& U) : BaseIO Bool
/-- Has `syncOutKeep` nothing to do? The beginning of the ring of `ringDirty`; `pinned`, `curCtx`, `ctxSeen`, `syncHead`, `curExc`, `handledP`,
`lateRefs`; `cellsSamePrim` is asked after it. An exception that is being handled is left to `handledOut`. -/
@[extern c inline "({ lean_object* c_ = ((lean_ref_object*)#3)->m_value; \
  (uint8_t)(((size_t*)#1)[12] == #1 && ((lean_ref_object*)#2)->m_value == lean_box(0) && !lean_is_scalar(c_) && lean_ptr_tag(c_) == 21 \
    && (size_t)lean_ctor_get(c_, 1) + 4 == lean_unbox_usize(((lean_ref_object*)#4)->m_value) && lean_unbox_usize(((lean_ref_object*)#5)->m_value) == 0 \
    && lean_is_scalar(((lean_ref_object*)#6)->m_value) \
    && lean_unbox_usize(((lean_ref_object*)#7)->m_value) == 0 && lean_array_size(((lean_ref_object*)#8)->m_value) == 0); })"]
private opaque calmOutPrim (ring : USize) (pinned curCtx ctxSeen syncHead curExc handledP lateRefs : @& U) : BaseIO Bool
initialize seenRing : USize ← ringOp ringSeen 4 0
initialize dirtyRing : USize ← ringOp ringDirty 4 0
@[noinline] def calmIn : BaseIO Bool := do
  calmInPrim (← tstate.get) Off.ts.datastack_top Off.ts.context Off.ts.exc_info noneC seenRing stackNo.ref ctxP.ref handledP.ref lookSoon.ref syncHead.ref

/-- Before Lean runs: C may have written into the lists, which are looked at when they are read. -/
partial def syncInAll : M Unit := do
  moved
  let h ← syncHead.get
  if h != 0 then walkIn h
  again (← ringOp ringSeen 2 0)
  lookNow
  handledIn
where
  again (n : USize) : BaseIO Unit := do
    if n != 0 then
      markCell (← peek (n + 56)) 1 0
      again (← ringOp ringSeen 2 0)
@[inline] def syncIn : M Unit := .of do if ← calmIn then return .ok () else syncInAll.run
@[extern c inline "({ size_t* p_ = (size_t*)#1; (uint8_t)((size_t)((lean_ref_object*)p_[4])->m_value == p_[3]); })"] private opaque cellSamePrim (p : USize) : BaseIO Bool
/-- Do all these blocks, or more than 16, show what is in their cells? -/
@[extern c inline "({ lean_object* a_ = ((lean_ref_object*)#1)->m_value; size_t n_ = lean_array_size(a_); uint8_t r_ = 1; \
  if (n_ <= 16) for (size_t i_ = 0; i_ < n_ && r_; i_++) { size_t* p_ = (size_t*)lean_unbox_usize(lean_array_cptr(a_)[i_]); r_ = (size_t)((lean_ref_object*)p_[4])->m_value == p_[3]; } r_; })"]
private opaque cellsSamePrim (lent : @& U) : BaseIO Bool
/-- Note what the cell `u` holds, for its block. -/
def cellNote (p : USize) (u : U) (v : Value) : BaseIO Unit := do
  let old ← peek (cellSeen p)
  poke (cellSeen p) (← ownV v)
  poke (cellSeen p + 8) u.raw
  markCell u.raw 2 0
  dropWord old
/-- Blocks of cells show what is in the cells: when there are more than `most` of them, it can wait. -/
@[noinline] def settleCells (most : Nat) : BaseIO Unit := do
  let n := (← cellsLent.get).size
  if n > most then return
  -- from the end: when one goes after what was done for another one, the last one takes its place, which was looked at
  for i in [0:n] do
    let some p := (← cellsLent.get)[n - 1 - i]? | continue
    if ← cellSamePrim p then continue
    let .obj _ _ (.opq u) ← getV (← peek (wordAt p)) | continue
    let v ← (u.ref Value).get
    let old ← peek (p + 16)
    let same ← if old == 0 then pure (v matches .unbound) else match ← (fromC old).toBaseIO with | .ok x => pure ((← x.is v)) | .error _ => pure true
    cellNote p u v
    if !same then
      poke (p + 16) (← if v matches .unbound then pure 0 else toC v)
      if old != 0 then lateRefs.modify (·.push old)

@[noinline] def calmOut : BaseIO Bool := do
  if ← calmOutPrim dirtyRing pinned.ref curCtx.ref ctxSeen.ref syncHead.ref curExc.ref handledP.ref lateRefs.ref then cellsSamePrim cellsLent.ref else return false
/-- Before C runs: what Lean wrote into lists, the sizes of dicts and sets, the places of the bytes of bytearrays. -/
partial def syncOutAll : BaseIO USize := do
  if ← pinned.get then (← pinSync.get)
  let ctx ← keyOf (← curCtx.get)
  if ctx != (← ctxSeen.get) then ctxOut ctx
  let h ← syncHead.get
  if h != 0 then bytesOut (← walkOut h)
  changes (← ringOp ringDirty 2 0)
  if (← cellsLent.get).size > 0 then settleCells 16
  let was ← handledOut
  late
  return was
where
  /-- Some may have to wait again (`mirrorFree`). -/
  late : BaseIO Unit := do
    let l ← lateRefs.get
    if l.size > 0 then
      lateRefs.set #[]
      for q in l do decRef q
      if !(← stackLow) then late
  changes (n : USize) : BaseIO Unit := do
    if n == sizesNode then
      sizes
      changes (← ringOp ringDirty 2 0)
    else if n != 0 then
      let r ← peek (n + 56)
      markCell r 2 0
      if ← writeNode n then listOut n (← rdList (← revive r))
      let p ← peek (n + 16)
      if ← andAlso ((← peek (n + 64)) == 1) (return (← peek (n + 48)) == Off.dict.ma_used) then poke (p + Off.dict.ma_version_tag) (← nextDictTag)
      if (← peek (n + 64)) == 1 && (← peek (extraAt p)) != 0 then (← settleHook.get) p (← revive r)
      changes (← ringOp ringDirty 2 0)
  sizes : BaseIO Unit := do
    let p ← peek (sizesNode + 24)
    if p != 0 then
      poke (sizesNode + 24) 0
      size (← peek (sizesNode + 16)) p
    if (← sizesDue.get).size > 0 then
      for r in ← sizesDue.modifyGet fun a => (a, #[]) do
        let p ← mirrorGet r
        if p != 0 then if ← sized p then size r p
  /-- The block holds the value, so the cell is there as long as the block. -/
  size (r p : USize) : BaseIO Unit := do
    markCell r 2 0
    if (← tyOf p) == (← dictTy) then
      writeSize r (p + Off.dict.ma_used)
      poke (p + Off.dict.ma_version_tag) (← nextDictTag)
    else writeSize r (p + Off.set.used)
    if (← peek (extraAt p)) != 0 then (← settleHook.get) p (← revive r)
  bytesOut (n : USize) : BaseIO Unit := do
    if n != 0 then
      let w ← peek (wordAt (← peek (n + 16)))
      if w != 0 then if let .bytearray r := (← getV w).prim then unshare (r.ref ByteArray)
      bytesOut (← walkOut n)
  /-- C may write into these bytes: they must not be those of another value. -/
  unshare (c : Cell ByteArray) : BaseIO Unit := do
    let b ← c.get
    c.set (roomy b)
@[inline] def syncOutKeep : BaseIO USize := do if ← calmOut then return 0 else syncOutAll
/-- The same, for good. -/
def syncOut : BaseIO Unit := do
  if !(← calmOut) then
    let was ← syncOutAll
    if was > 1 then decRef (was &&& ~~~1)

-- ============================================================
-- End of a mirror
-- ============================================================

/-- Offsets of the references that the block of a value owns, but for the items of tuples and lists. -/
def ownedFields (fl : USize) (v : Value) : List USize :=
  if fl &&& fExc != 0 then [Off.exc.args, Off.exc.traceback, Off.exc.context, Off.exc.cause] else
  match v.prim with
  | .slice .. => [Off.slice.start, Off.slice.stop, Off.slice.step]
  | .meth _ f _ => if cBound f then [] else [Off.meth.im_func, Off.meth.im_self]
  | .dview .. | .mproxy _ => [16]
  | _ => []
/-- The same for the blocks that other files fill. -/
initialize moreFree : Cell (Array (Value → USize → BaseIO Unit)) ← mkCell (Array.replicate 5 fun _ _ => pure ())
def moreFree.also (kind : Nat) (f : Value → USize → BaseIO Unit) : BaseIO Unit := do
  let old := (← moreFree.get)[kind]!
  moreFree.modify (·.set! kind fun v p => do old v p; f v p)
/-- For the block of a value of kind 0 or 2 (`moreKind`) that goes to sleep: `codeRest`, `funcRest` once it has given back all but `restFields`, or 0 with nothing done. -/
initialize moreRest : Cell (Value → USize → BaseIO USize) ← mkCell fun _ _ => pure 0

/-- Is the value of this word, and the list or tuple in it, held by nobody else? Also true of the word 0. -/
@[extern c inline "({ lean_object* v_ = (lean_object*)#1; int a_ = v_ ? v_->m_rc : 1; int b_ = !v_ ? 1 : lean_ctor_num_objs(v_) == 1 && !lean_is_scalar(lean_ctor_get(v_, 0)) ? lean_ctor_get(v_, 0)->m_rc : 0; \
  (uint8_t)((a_ == 1 || a_ == -1) && (b_ == 1 || b_ == -1)); })"]
private opaque alonePrim (w : USize) : BaseIO Bool
def alone (w : USize) : BaseIO Bool := if w == 0 then pure true else alonePrim w
/-- `tp_traverse` and `tp_clear` of built-in types: what they hold is a value of Lean, which the collector visits by itself. -/
@[export PyLean_noTraverse] def noTraverse (_p _visit _arg : USize) : BaseIO USize := return 0
@[export PyLean_noClear] def noClear (_p : USize) : BaseIO USize := return 0

/-- The frame that `poolDrop` has just taken out of `pool` and gives back, or 0. While it is set `pool` has no line for this block: a line owns a reference, and the
block has none left when `claimFrame` runs. Set and cleared around one `decRef`; no other code runs in between when that one is the last. -/
initialize leaving : Cell USize ← mkCell 0
/-- The block of a frame goes to the pool of this stack. greenlet keeps the address of the frame where a stack stopped without a reference,
and releases it as its own when that stack will not run again (its thread is over): the reference was the one of the pool of that stack. -/
def claimFrame (p : USize) : BaseIO Unit := do
  let now ← stackNo.get
  match (← framePool.get)[p]? with
  | some n =>
    if (← leaving.get) != p then if n == now then if (← pool.get).any (poolBlock · == p) then return
    if let some s := (← pools.get)[n]? then if n != now then if let some i := s.refs.findIdx? (poolBlock · == p) then
      pools.modify (·.insert n { s with refs := s.refs.extract 0 i ++ s.refs.extract (i + 1) s.refs.size })
  | none => pure ()
  framePool.modify (·.insert p now)
  poolKeep p
/-- Blocks of modules of `sys.modules` from which C borrowed something, kept with it, and the interpreter that they belong to (`place`). -/
initialize keptMods : Cell (Array (USize × USize)) ← mkCell #[]
def inModules (r : U) : BaseIO Bool := do
  let some n := ((← rdDict r).getStr? "__name__").bind Value.text? | return false
  let some (.module q) := (← rdDict sysModules).getStr? n | return false
  return q.addr == r.addr
/-- No reference to the type of a class written in Python is left: that of the class went with it. -/
def endType (p : USize) : BaseIO Unit := do
  let w ← peek (p + Off.ty.tp_cache)
  let .cls r ← getV w | return
  -- C code gave back more than it took: this one stays
  if ← typeLives p then return ← poke p immortal
  typeGone
  if (← mirrorGet r.raw) == p then discard <| table 0 2 r.raw 0
  -- a class that was only emptied is in its own `mro`
  if !(← emptied r.raw) then modCls r ({ · with mro := #[], bases := #[] })
  let mt ← tyOf p
  let mut out := #[]
  for o in [Off.ty.tp_dict, Off.ty.tp_mro, Off.ty.tp_bases, Off.ty.tp_base, Off.ht.ht_name, Off.ht.ht_qualname, Off.ht.ht_slots] do
    let q ← peek (p + o)
    poke (p + o) 0
    if q != 0 then out := out.push q
  -- else `tp_dealloc` of the metaclass does it
  if (← peek (mt + Off.ty.tp_dealloc)) == (← symAddr "PyLean_dealloc") then out := out.push mt
  cfree (← peek (p + Off.ty.tp_name))
  let members := p + (← peek (mt + Off.ty.tp_basicsize))
  for i in [0:(← peek (p + Off.var.ob_size)).toNat] do cfree (← peek (members + 40 * i.toUSize))
  blockFree p
  dropWord w
  for q in out do decRef q
/-- The short end of a block, for the frequent types: what the rest of `mirrorFree` does for it, without the questions that have one answer here. False, and nothing
done, if it is not for this block. When a block may end this way:
1. its type is the built-in one itself, no subclass: no attributes, no `tp_free` or finalizer of C, no cell that a module of Lean keeps;
2. it lent nothing and noted nothing (`extraAt` is 0): no block of an item depends on it;
3. nothing else has its value, nor the text or the array in it (`alone`): no program can meet the object again. So nothing has to wait in `pool` for C
   code (`heldStill` is false), the block does not sleep, and no list is to be looked at again for its end (`lookSoon`).
Only what C sees changes: the line of the table, if it is of this block, the references that the block owns, its memory. The value is given back as it is, by the
reference that the block had, and Lean ends it. This comes before the items: those that only the value had need not wait in `pool`. -/
@[noinline] def shortEnd (p ty : USize) : BaseIO Bool := do
  if (← peek (extraAt p)) != 0 then return false
  let w ← peek (wordAt p)
  if !(← alone w) then return false
  let key ← peek (keyAt p)
  if key != 0 then discard <| table 0 2 key p
  if (← peek (heldAt p)) != 0 then discard <| heldFreed 1
  -- its node leaves the cell, which is still there; what C wrote last is for nobody
  if ty == listTyP () then dropNode p
  poke (wordAt p) 0
  endWord w
  if ty == listTyP () then
    let its ← peek (p + Off.list.ob_item)
    dropItems its (← peek (p + Off.var.ob_size)).toNat
    cfree its
  else if ty == tupleTyP () then dropItems (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size)).toNat
  else if (← peek32 (p + Off.ascii.state)) &&& 0x40 == 0 then cfree (← peek (p + Off.compact.utf8))
  -- as in `blockFree`
  poke (p + 8) 0xDDDDDDDDDDDDDDDD
  cfree (p - prefixSize)
  decRef ty
  return true
/-- `tp_dealloc` of every type of Lean. -/
@[export PyLean_dealloc] def mirrorFree (p : USize) : BaseIO Unit := do
  -- its memory is not ours to give back
  if ← apart p then if ← isGuest p then return ← poke p 1
  let ty ← tyOf p
  let fl ← flagsOf ty
  if fl &&& fType != 0 then if (← flagsOf p) &&& fOurs != 0 then return ← endType p
  -- what is nested without end ends in several times, as with the trashcan of CPython
  if fl &&& fMirror != 0 && fl &&& (fInt ||| fBytes ||| fStr) == 0 then if ← stackLow then
    poke p 1
    lateRefs.modify (·.push p)
    return
  let plain := fl &&& (fInt ||| fBytes ||| fStr ||| fTuple) != 0 || ty == (← floatTy)
  -- one test after the other: a long `&&` allocates a function for its last part, at each end of an object
  let quick ← if fl &&& fMirror == 0 then pure false else if plain then pure true else if ty == cfuncTyP () || ty == (← dictTy) then pure true else pure (ty == (← attrErr.get))
  if quick then if (← peek (wordAt p)) == 0 then if (← peek (extraAt p)) == 0 then
    -- never looked at by Lean
    if !plain then for o in ← rawFields ty do decRef? (← peek (p + o))
    if fl &&& fTuple != 0 then
      dropItems (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size)).toNat
    else if fl &&& fStr != 0 then
      if (← peek32 (p + Off.ascii.state)) &&& 0x40 == 0 then cfree (← peek (p + Off.compact.utf8))
    if (← peek (heldAt p)) != 0 then discard <| heldFreed 1
    cfree (p - prefixSize)
    decRef ty
    return
  if ty == (← floatTy) || ty == (← intTy) then if (← peek (extraAt p)) == 0 then
    -- a number that Lean knows
    unbindC p
    if (← peek (heldAt p)) != 0 then discard <| heldFreed 1
    cfree (p - prefixSize)
    decRef ty
    return
  if ty == strTyP () || ty == tupleTyP () || ty == listTyP () then if ← shortEnd p ty then return
  if fl &&& fType != 0 then typeGone
  -- an object that C++ made with `new` has no prefix, and its type says so
  let prefixed := fl &&& (fMirror ||| fPayload ||| fAttrs) != 0
  let key ← if prefixed then peek (keyAt p) else pure 0
  let w ← if prefixed then peek (wordAt p) else pure 0
  if key != 0 && fl &&& fMirror != 0 && (fl &&& (fStr ||| fBytes ||| fTuple ||| fList) != 0 || ty == frameTyP ()) then if (← poolLevel.get) != 0 then
    if ← heldStill p w key fl ty then if (← mirrorGet key) == p then
      poke p 1
      if ty == frameTyP () then claimFrame p else poolKeep p
      return
  let mine ← if key == 0 then pure false else pure ((← mirrorGet key) == p)
  -- code that keeps what it borrowed from a module relies on `sys.modules`, which has it
  if mine && fl &&& fMirror != 0 && w != 0 then if (← peek (extraAt p)) != 0 then if let .module r := ← getV w then if ← inModules r then
    poke p 1
    let n ← place.get
    keptMods.modify (·.push (p, n))
    return
  let sleeps ← if mine && fl &&& fMirror != 0 && w != 0 then
      if !hasCell (← getV w) then pure false else heldStill p w key fl ty
    else pure false
  if mine then discard <| table 0 2 key 0
  let bits ← if sleeps then if staysFull (← getV w) then keepFull p else pure 0 else pure 0
  if fl &&& fMirror != 0 && w != 0 then
    let r ← peek (heldAt p)
    if r != 0 then if !(← alone w) then lookSoon.modify (·.push r)
  let v ← if w == 0 then pure Value.none else getV w
  if w == 0 then if ← viewOf ty then decRef? (← peek (p + 16))
  let kind := moreKind v v.prim
  let rest ← if sleeps then if kind == 0 || kind == 2 then (← moreRest.get) v p else pure 0 else pure 0
  if fl &&& fTuple != 0 then
    dropItems (p + Off.tuple.ob_item) (← peek (p + Off.var.ob_size)).toNat
  else if fl &&& (fList ||| fDict) != 0 || (v.prim matches .set _ | .bytearray _) then
    if fl &&& fList != 0 && w != 0 then if !(← alone w) then
      -- what C wrote last, for those who have the list in Lean
      let n ← mirrorAt (p + 1)
      if n != 0 then if ← listChanged n then
        -- which holds the object for a while: this must not end it a second time
        poke p 1
        lookIn (← peek (n + 56))
    if (← peek (sizesNode + 24)) == p then poke (sizesNode + 24) 0
    if fl &&& fMirror == 0 then dropNode p else match v with
      | .dict r => tagGone r.raw p
      | .set r => if (← nodesOf r.raw) == 0 then markCell r.raw 0 2
      | _ => dropNode p
    if fl &&& fList != 0 then
      let its ← peek (p + Off.list.ob_item)
      dropItems its (← peek (p + Off.var.ob_size)).toNat
      cfree its
  else if fl &&& fStr != 0 then
    let st ← peek32 (p + Off.ascii.state)
    if st &&& 0x40 == 0 then cfree (← peek (p + Off.compact.utf8))
    -- the characters of an instance of a subclass stand in a block of their own
    -- (C code may have made it, with `PyObject_Malloc`, as `unicode_subtype_new` does)
    if st &&& 0x20 == 0 && fl &&& fMirror == 0 then
      let d ← peek (p + Off.uni.data)
      if d != 0 then discard <| callRaw (← symAddr "PyObject_Free") d
  else
    for o in ownedFields fl v do decRef? (← peek (p + o))
    if rest == 0 then if let some f := (← moreFree.get)[kind]? then f v p
  -- what it lent goes with it; for objects with attributes these are at this place instead
  if fl &&& fAttrs == 0 && fl &&& (fMirror ||| fPayload) != 0 then
    let x ← peek (extraAt p)
    if x != 0 then
      let e ← ((← getU x).ref Extra).modifyGet fun e => (e, { e with lent := {}, old := #[], mem := #[] })
      for (_, q) in e.lent do decRef q
      for q in e.old do decRef q
      for m in e.mem do cfree m
  if fl &&& fMirror == 0 then
    -- an instance of a C type that has this one as base; its type is not ours to release
    discard <| callRaw (← peek (ty + Off.ty.tp_free)) p
    return
  -- not if what it owned gave the object to C again as it ended
  if sleeps then if (← mirrorAt key) == 0 then
    let x ← peek (extraAt p)
    poke (wordAt p) 0
    poke (extraAt p) 0
    -- all but the fields from 16 to 40 of what stays full
    if rest == 0 then if bits == 0 then wipe p (← roomOf p) else wipe (p + 32) ((← roomOf p) - 32)
    poke p 1
    poke (extraAt p) w
    poke (workAt p) (sleepBit ||| bits ||| rest ||| sleepKind v ||| (← shapeAt w))
    mirrorSet key p
    markCell (key &&& ~~~7) 4 0
    numAsleep.modify (· + 1)
    dropWord w
    dropWord x
    if (← numAsleep.get) > (← sleepLimit.get) then sweepSleepers
    return
  frameGone p ty
  if bits != 0 then
    if bits &&& held24 != 0 then decRef? (← peek (p + 24))
    if bits &&& held32 != 0 then decRef? (← peek (p + 32))
  for o in restFields rest do decRef? (← peek (p + o))
  -- it left the table before all this, and another block may have its place there
  poke (keyAt p) 0
  blockFree p
  decRef ty

/-- Is this number, read from its block, the value `v`? -/
def sameNum (r : Except Value Value) (v : Value) : BaseIO Bool := return match r, v with
  | .ok (.int a), .int b => a == b
  | .ok (.float a), .float b => a.toBits == b.toBits
  | _, _ => false

/-- Has the block of this object the prefix where what it lends is noted? Objects of C types may stand anywhere, static types in the data of
their library. -/
def keeps (p : USize) : BaseIO Bool := do
  let fl ← flagsOf (← tyOf p)
  return fl &&& (fMirror ||| fPayload) != 0 && fl &&& fAttrs == 0
/-- Borrowed reference to an item, kept by the object it is in, or until the call of C code returns if that object cannot. -/
def lend (c : USize) (tag : UInt64) (v : Value) : BaseIO USize := do
  let q ← toC v
  -- what is fixed needs no keeper
  if neg32 (← peek q) then return q
  if !(← keeps c) then
    poolAdd q
    return q
  let e ← extraOf c
  if let some x := (← e.get).lent[tag]? then
    let same ← if x == q then pure true else do
      let w ← peek (wordAt x)
      if (← keyOf v) != 0 then pure false
      else if w != 0 then (·.1) <$> sameObj (← getV w) v
      else sameNum (← (fromC x).toBaseIO) v
    if same then
      decRef q
      return x
    retire e x
  e.modify fun e => { e with lent := e.lent.insert tag q }
  return q
where
  /-- CPython would have released it: only the latest ones are kept, for C code that looks at one a last time. -/
  retire (e : Cell Extra) (x : USize) : BaseIO Unit := do
    e.modify fun e => { e with old := e.old.push x }
    let l := (← e.get).old
    if l.size > 512 then
      e.modify fun e => { e with old := l.extract 256 l.size }
      for i in [0:256] do decRef l[i]!
def unlend (c : USize) (tag : UInt64) : BaseIO Unit := do
  if !(← keeps c) then return
  if (← peek (extraAt c)) == 0 then return
  let e ← extraOf c
  if let some q := (← e.get).lent[tag]? then
    e.modify fun e => { e with lent := e.lent.erase tag }
    decRef q

-- ============================================================
-- Exceptions, calls in both directions
-- ============================================================

/-- Make an exception the current one of the thread. -/
def setErr (e : Value) : BaseIO Unit := do
  let at_ := (← tstate.get) + Off.ts.current_exception
  let p ← toC e
  if let .exc r := e.prim then if (← nativeOf e) == 0 then fillExc p r
  let old ← peek at_
  poke at_ p
  decRef? old
/-- Take the current exception. -/
def getErr : BaseIO (Option Value) := do
  let at_ := (← tstate.get) + Off.ts.current_exception
  let p ← peek at_
  if p == 0 then return none
  poke at_ 0
  let r ← (takeC p).toBaseIO
  let e := match r with | .ok e => e | .error e => e
  -- C code found no memory and says so: once is enough
  if isCls (typeOf e) (excT "MemoryError") then discard <| keepAside 2
  return some e
def errSet : BaseIO Bool := return (← peek ((← tstate.get) + Off.ts.current_exception)) != 0

/-- The exception that `PyErr_SetObject(c, v)` sets. -/
def newExc (c v : Value) : M Value := do
  if !(← isSubclassRaw c baseExcT) then raise "SystemError" s!"_PyErr_SetObject: exception {← reprV c} is not a BaseException subclass"
  let t ← typeOfM v
  if ← isSubclassRaw t baseExcT then if ← isSubclass t c then return v
  try
    let e ← match v.prim with
      | .none => call c #[]
      | .tuple a => call c a
      | _ => call c #[v]
    if !(← isSubclassRaw (← typeOfM e) baseExcT) then
      typeError s!"calling {← reprV c} should have returned an instance of BaseException, not {← tpName (← typeOfM e)}"
    return e
  catch e => do
    let args ← try reprV v catch _ => pure "<unknown>"
    try discard <| call (← getattr e "add_note") #[mkText s!"Normalization failed: type={← tpName c} args={args}"] catch _ => pure ()
    throw e

/-- The exception on its way goes to C, with the result `bad`. -/
@[noinline] def givenUp (bad : USize) : BaseIO USize := do
  let e ← takeErr
  -- C code may look at it before it comes to a handler
  if let .exc r := e.prim then if (← rdExc r).context matches .none then setContext e (← curExc.get)
  setErr e
  return bad
/-- Body of an exported function that may run any code. -/
@[inline] def api (bad : USize) (act : M USize) : BaseIO USize := do
  let i ← syncIn.run
  let r ← if i.isErr then givenUp bad else
    let r ← act.run
    if h : r.isErr then givenUp bad else pure (r.get h)
  syncOut
  return r
/-- Body of an exported function that touches no container. -/
@[inline] def leaf (bad : USize) (act : M USize) : BaseIO USize := do
  let r ← act.run
  if h : r.isErr then givenUp bad else return r.get h
/-- Can a small part of what is kept aside for the time without memory hold this? That is where `calloc` gets it then; there may be no place for more. -/
@[inline] def smallRoom (size : USize) : Bool := size ≤ 0x200000
/-- `quickNew` for a size that C code gives: 0, with `MemoryError`, if it is too much. -/
def newBlockC (ty size : USize) : BaseIO USize := do
  if smallRoom size then return ← quickNew ty size
  let p ← blockAlloc size
  if p == 0 then return ← leaf 0 outOfMemory
  poke p 1
  poke (p + 8) ty
  incRef ty
  return p
/-- `calloc` in the same way. -/
def callocC (size : USize) : BaseIO USize := do
  if smallRoom size then return ← calloc size
  let p ← tryCalloc size
  if p == 0 then leaf 0 outOfMemory else return p
/-- Body of an exported function that returns a new reference. -/
@[inline] def obj (act : M Value) : BaseIO USize := do
  let i ← syncIn.run
  let r ← if i.isErr then givenUp 0 else
    let r ← act.run
    if h : r.isErr then givenUp 0 else toC (r.get h)
  syncOut
  return r
/-- Body of an exported function that returns 0, or -1 with an exception. -/
@[inline] def int0 (act : M Unit) : BaseIO USize := api (0 - 1) do act; return 0
def ofBool (b : Bool) : USize := if b then 1 else 0

def borrow (v : Value) : BaseIO USize := do
  let p ← toC v
  poolAdd p
  return p
/-- Next item of an iterator on a list that C code has too, taken from its block, or 0: Lean would have to compare the whole list each time with
what it saw of it (see `lookIn`). -/
@[noinline] def listStep (o : USize) : BaseIO USize := do
  if o == 0 then return 0
  if (← flagsOf (← tyOf o)) &&& fMirror == 0 then return 0
  let w ← peek (wordAt o)
  if w == 0 then return 0
  let .iter _ r ← getV w | return 0
  let c := r.ref Iter
  let .list l i ← c.get | return 0
  let n ← nodesOf l.raw
  if n == 0 then return 0
  let p ← peek (n + 16)
  if i.toUSize ≥ (← peek (p + Off.var.ob_size)) then return 0
  let q ← peek ((← peek (p + Off.list.ob_item)) + i.toUSize * 8)
  if q != 0 then
    incRef q
    c.set (.list l (i + 1))
  return q
@[noinline] def poolDrop (n : Nat) : BaseIO Unit := do
  -- cut in place: the calls around this one may have thousands there
  let gone ← pool.modifyGet fun a => (a.extract n a.size, a.shrink n)
  if let (from_, _) :: _ ← poolSwept.get then if from_ ≥ n then poolSwept.modify (·.dropWhile (·.1 ≥ n))
  for q in gone do
    let p := poolBlock q
    if (← tyOf p) == frameTyP () then
      leaving.set p
      decRef p
      leaving.set 0
    else decRef p
  lookNow

/-- Release the long lists that only their blocks still hold, or `all` of them. -/
def dropKept (all : Bool) : BaseIO Unit := do
  let mut stay := #[]
  let mut go := #[]
  for (p, n) in ← kept.get do
    let c ← peek32 p
    if all || (c == 1 && (← alone (← peek (wordAt p)))) then go := go.push p else stay := stay.push (p, n)
  if go.isEmpty then return
  kept.set stay
  for p in go do decRef p

/-- Is this block one of ours, of a value that something else holds too? -/
@[extern c inline "({ extern lean_object* PyLean_dealloc(size_t); size_t* p_ = (size_t*)#1; uint8_t b_ = 0; if (*(size_t*)(p_[1] + #2) == (size_t)(void*)PyLean_dealloc) { lean_object* w_ = (lean_object*)p_[-4]; int rc_ = w_ && !lean_is_scalar(w_) ? w_->m_rc : 1; b_ = w_ ? rc_ != 1 && rc_ != -1 : p_[-5] == 1; } b_; })"]
private opaque sharedBlock (p off : USize) : BaseIO Bool
/-- Run the finalizers of the objects that a `Py_DECREF` of C code has just ended: CPython runs them there. The rest of what waits for a
safe point goes on waiting: C code may be in the middle of releasing one of its own objects. -/
@[noinline] def finalizeNow : BaseIO Unit := do
  let first ← deadRefs.modifyGet fun d => (d, 0)
  let last ← lastDead.get
  let due ← Gc.due.modifyGet fun b => (b, false)
  -- an exception that is set stays set
  let old ← getErr
  discard <| api 0 do runPending; return 0
  if let some e := old then setErr e
  if due then Gc.due.set true
  if first != 0 then
    let new ← deadRefs.modifyGet fun d => (d, first)
    if new == 0 then lastDead.set last else poke (last + 8) new
  if due || first != 0 then attention.set true

/-- `_Py_Dealloc`. C code goes on using an object that it has just put in a container, or got from an attribute, after the release of its
own reference: a container of ours holds the value and not the block, which stays then until the call of C code returns. -/
@[export PyLean_Py_Dealloc] def deallocC (p : USize) : BaseIO Unit := do
  if (← poolLevel.get) == 0 || !(← sharedBlock p Off.ty.tp_dealloc) then
    dealloc p
    -- the collector runs those it finds in its own order
    if (← deadObjs.get).size > 0 then if (← poolLevel.get) != 0 then if !(← collecting.get) then finalizeNow
    return
  poke p 1
  if (← tyOf p) == frameTyP () then claimFrame p else poolKeep p

/-- `Py_DECREF`, done by C code. -/
def decRefC (p : USize) : BaseIO Unit := do
  let n ← peek p
  if !neg32 n then
    poke p (n - 1)
    if n == 1 then deallocC p

/-- Let C code work on Python objects. -/
@[inline] def inC {α : Type} (act : BaseIO α) : M α := .of do
  let n := (← pool.get).size
  let level ← poolLevel.get
  poolLevel.set (n + 1)
  let was ← syncOutKeep
  let put ← if was == 0 then pure 0 else peek (← peek ((← tstate.get) + Off.ts.exc_info))
  let r ← act
  -- first of all: the call may return on another stack than it began on, with another pool
  let done ← syncIn.run
  poolLevel.set level
  if (← pool.get).size > n then poolDrop n
  if (← kept.get).size > 0 then dropKept false
  if was != 0 then handledBack put was
  if h : done.isErr then return done.fail h else return .ok r
/-- Call a C function that works on Python objects. -/
def callC (f : USize) (a b c d e g h i : USize := 0) : M USize := inC (callRaw f a b c d e g h i)
/-- C code between two steps of Lean, the release of an object for example. An exception that is set stays set, one that C leaves is only shown. -/
def between (act : BaseIO Unit) : BaseIO Unit := do
  let old ← getErr
  let r ← (inC act).toBaseIO
  let err ← getErr
  let show_ (e : Value) : BaseIO Unit := do (← unraisableHook.get) e "Exception ignored in: " .none
  if let some e := err then show_ e
  if let .error e := r then show_ e
  if let some e := old then setErr e
initialize deallocHook.set fun p => between do discard <| callRaw (← peek ((← tyOf p) + Off.ty.tp_dealloc)) p
initialize releaseRefs.set <| between do
  let mut d ← deadRefs.modifyGet fun d => (d, 0)
  while d != 0 do
    let p ← peek d
    let next ← peek (d + 8)
    cfree d
    d := next
    decRef p
@[noinline] def resultAll (r : USize) (what : BaseIO String) : M Value := do
  let err ← getErr
  if r == 0 then
    match err with
    | some e => throw e
    | none => raise "SystemError" s!"{← what} returned NULL without setting an exception"
  let v ← takeC r
  if let some e := err then
    let n ← mkExc (excT "SystemError") #[mkText s!"{← what} returned a result with an exception set"]
    if let .obj _ _ (.exc x) := n then modExc x ({ · with cause := e, context := e, suppress := true })
    throw n
  return v
/-- Value of the new reference that the C function `what` returned, or its exception. -/
@[inline] def result (r : USize) (what : BaseIO String := pure "a function") : M Value := .of do
  let bad ← if r == 0 then pure true else errSet
  if bad then (resultAll r what).run
  else if r == noneC then return .ok .none
  else (takeC r).run
/-- The exception of a C function that returned a negative `int`. -/
def status (r : USize) : M Int := do
  let n := Ffi.int32 (Ffi.toI r)
  if n < 0 then
    match ← getErr with
    | some e => throw e
    | none => raise "SystemError" "error return without exception set"
  return n
initialize legacyEnd.set fun v => do
  let .ok p ← (toC v : M _).toBaseIO | return
  let n ← peek p
  -- it is written for an object that nothing refers to, and leaves the references that it added
  poke p 0
  between do discard <| callRaw (← peek ((← tyOf p) + Off.ty.tp_del)) p
  poke p (n + (← peek p))
  decRef p

-- ============================================================
-- Start
-- ============================================================

/-- `__doc__` and `__text_signature__` of a documentation string. -/
def splitDoc (name doc : String) : Value × Value :=
  if doc.isEmpty then (.none, .none) else
  if doc.startsWith (name ++ "(") then
    match doc.splitOn ")\n--\n\n" with
    | sig :: rest@(_ :: _) => (if rest == [""] then .none else mkText (")\n--\n\n".intercalate rest), mkText ((sig.drop name.length).toString ++ ")"))
    | _ => (mkText doc, .none)
  else (mkText doc, .none)

/-- Every built-in class, by module and name. -/
partial def allClasses : BaseIO (Std.HashMap String Value) := do go objectT {}
where
  go (c : Value) (m : Std.HashMap String Value) : BaseIO (Std.HashMap String Value) := do
    let .cls r := c | return m
    let d ← rdCls r
    if !d.builtin then return m
    let mut m := m.insertIfNew (d.module ++ "." ++ (if d.qual.isEmpty then d.name else d.qual)) c
    for (a, k) in d.subs do if k == 0 then m ← go (.cls (← revive a)) m
    return m

/-- The variables that repeat the settings (`Py_VerboseFlag`…). -/
def writeFlags (t : CfgTable) : BaseIO Unit := do
  for (k, v) in ← sysGlobalsOf t do
    if let .int n := v then if let some p ← sym? k then poke32 p (Ffi.usz n).toUInt32
initialize flagsHook.set writeFlags

@[extern c inline "({ extern char _PyRuntime[]; (size_t)_PyRuntime +\n%:ifdef __APPLE__\n2416\n%:else\n3000\n%:endif\n; })"] private opaque preconfigPrim (u : UInt8) : BaseIO USize
/-- Where `_PyRuntime.preconfig` is (`Off.rt.preconfig`). Asked before the start, when `Ffi.isMac` is not known. -/
@[noinline] def preconfigP : BaseIO USize := preconfigPrim 0
/-- `_PyRuntime.preconfig`: ten integers, in the order of `preTable`. -/
def writePre (t : CfgTable) : BaseIO Unit := do
  let p ← preconfigP
  for ((k, _), i) in t.zipIdx do poke32 (p + 4 * i.toUSize) (Ffi.usz (t.int k)).toUInt32

/-- Fill `_PyRuntime` as CPython does at its start: its constant objects, its settings, and the empty name that the parser gives for an expression that it does not need. -/
private def fillRuntime : BaseIO Unit := do
  let rt := runtimeP ()
  let text (p : USize) (n : USize) (state : UInt32) : BaseIO Unit := do
    poke p immortal
    poke (p + 8) (← strTy)
    poke (p + Off.ascii.length) n
    poke (p + Off.ascii.hash) (0 - 1)
    poke32 (p + Off.ascii.state) state
  -- texts of ASCII, one after the other: compact, and allocated for ever
  let texts (at_ : USize) (l : Array String) : BaseIO Unit := do
    let mut p := at_
    for s in l do
      text p s.utf8ByteSize.toUSize 0xE4
      putBytes (p + asciiSize) s.toUTF8
      p := (p + asciiSize + s.utf8ByteSize.toUSize + 8) &&& (0 - 8)
  texts (rt + Off.rt.literals) runtimeLiterals
  texts (rt + Off.rt.identifiers) runtimeIds
  for i in [0:128] do
    let c := i.toUSize
    text (rt + Off.rt.ascii + 48 * c) 1 0xE4
    poke8 (rt + Off.rt.ascii + 48 * c + asciiSize) i.toUInt8
    text (rt + Off.rt.latin1 + 64 * c) 1 0xA4
    poke8 (rt + Off.rt.latin1 + 64 * c + compactSize) (i + 128).toUInt8
  for i in [0:262] do
    let p := rt + Off.rt.small_ints + 32 * i.toUSize
    poke p immortal
    poke (p + 8) (← intTy)
    fillInt p ((i : Int) - 5)
  let bytes (p n : USize) : BaseIO Unit := do
    poke p immortal
    poke (p + 8) (← bytesTy)
    poke (p + Off.var.ob_size) n
    poke (p + Off.bytes.ob_shash) (0 - 1)
  bytes (rt + Off.rt.bytes_empty) 0
  for i in [0:256] do
    let p := rt + Off.rt.bytes_characters + 48 * i.toUSize
    bytes p 1
    poke8 (p + Off.bytes.ob_sval) i.toUInt8
  poke (rt + Off.rt.tuple_empty) immortal
  poke (rt + Off.rt.tuple_empty + 8) (← tupleTy)
  let name := rt + Off.rt.dummy_name
  poke32 name Off.rt.nameKind.toUInt32
  -- the literal `""`, after the 13 others; `Load`
  let mut empty := rt + Off.rt.literals
  for s in runtimeLiterals.takeWhile (· != "") do empty := (empty + asciiSize + s.utf8ByteSize.toUSize + 8) &&& (0 - 8)
  poke (name + Off.expr.id) empty
  poke32 (name + Off.expr.ctx) 1
  poke32 (name + Off.expr.lineno) 1
  poke32 (name + Off.expr.end_lineno) 1
  for o in [Off.rt.preinitialized, Off.rt.core_initialized, Off.rt.initialized] do poke32 (rt + o) 1
  let t ← tstate.get
  poke (rt + Off.rt.main) (← peek (t + Off.ts.interp))
  poke (rt + Off.rt.main_thread) (← peek (t + Off.ts.thread_id))
  let cf ← config.get
  writePre (← preTable cf (← match ← givenTable.get with | some t => pure t | none => do tableOf cf (← places.get)))

/-- Fill the data symbols, once, before the first extension module is loaded. -/
def start : M Unit := do
  if ← started.get then return
  if (← sym? "PyLong_Type").isNone then raise "ImportError" "this program does not export the symbols of the C API"
  started.set true
  let cf ← config.get
  -- `debug`, `malloc_debug`, `pymalloc_debug`
  if [2, 4, 6].contains cf.allocator then (← debugAlloc.get)
  let fixed (p : USize) (v : Value) : BaseIO Unit := do
    poke p immortal
    poke (wordAt p) (← ownV v)
  -- constants first: classes have them in their dictionaries
  for (p, v) in [(noneC, Value.none), (trueP (), .bool true), (falseP (), .bool false), (ellipsisP (), .ellipsis), (notImplP (), .notImpl)] do fixed p v
  fillInt (trueP ()) 1
  fillInt (falseP ()) 0
  for i in [0:262] do
    let n : Int := (i : Int) - 5
    fixed (smallInt n) (.int n)
    fillInt (smallInt n) n
  -- the state of the thread
  let t ← calloc tsSize
  poke (t + Off.ts.interp) (← calloc interpRoom)
  poke32 (t + Off.ts.py_recursion_limit) (← recLimit.get).toUInt32
  poke32 (t + Off.ts.py_recursion_remaining) (← recLimit.get).toUInt32
  poke32 (t + Off.ts.c_recursion_remaining) 10000
  poke (t + Off.ts.cframe) (t + Off.ts.root_cframe)
  poke (t + Off.ts.exc_info) (t + Off.ts.exc_state)
  poke (t + Off.ts.thread_id) (Ffi.usz (← Ffi.c "pthread_self" #[]))
  poke (t + Off.ts.native_thread_id) (Ffi.usz (← Ffi.gettid))
  poke32 (t + Off.ts.gilstate_counter) 1
  poke (t + Off.ts.id) 1
  tstate.set t
  stackOf t
  -- types
  let all ← allClasses
  let mut names : Std.HashMap String String := {}
  for (n, i) in (typeInfos.get).toList do if !i.sym.isEmpty then names := names.insert i.sym n
  let mut syms := #[]
  for s in typeSymbols do
    let n := names[s]?.getD ""
    let c ← match all[n]? with
      | some c => pure c
      | none => mkType (((n.splitOn ".").getLast?).getD s) (some objectT)
    if let .cls r := c then symbolOf.modify (·.insert r.raw s)
    syms := syms.push c
  for c in syms do discard <| typeC c
  for (p, c) in [(noneC, noneT), (trueP (), boolT), (falseP (), boolT), (ellipsisP (), ellipsisT), (notImplP (), notImplT)] do poke (p + 8) (← typeC c)
  let intTy ← typeC intT
  for i in [0:262] do poke (smallInt ((i : Int) - 5) + 8) intTy
  for s in excSymbols do
    let n := (s.drop 6).toString
    let n := if n == "EnvironmentError" || n == "IOError" then "OSError" else n
    let some c := excTypes[n]? | raise "SystemError" s!"no exception for {s}"
    poke (← symAddr s) (← typeC c.1)
  -- plain variables
  let var (n : String) (v : USize) : BaseIO Unit := do poke (← symAddr n) v
  var "Py_Version" 0x030c10f0
  var "Py_hexdigits" (← cdup "0123456789abcdef")
  var "PyStructSequence_UnnamedField" (← cdup "unnamed field")
  var "Py_FileSystemDefaultEncoding" (← cdup "utf-8")
  var "Py_FileSystemDefaultEncodeErrors" (← cdup "surrogateescape")
  writeFlags (← match ← givenTable.get with | some t => pure t | none => do tableOf cf (← places.get))
  poke32 (← symAddr "_Py_HashSecret_Initialized") 1
  poke (← symAddr "_Py_HashSecret") hashKey0.toUSize
  poke ((← symAddr "_Py_HashSecret") + 8) hashKey1.toUSize
  let swapped ← symAddr "_Py_SwappedOp"
  for (o, i) in [4, 5, 2, 3, 0, 1].zipIdx do poke32 (swapped + i.toUSize * 4) o.toUInt32
  -- `pyctype.c`: 1 lower, 2 upper, 4 digit, 8 hexadecimal digit, 16 space
  let (tab, low, up, space) := (← symAddr "_Py_ctype_table", ← symAddr "_Py_ctype_tolower", ← symAddr "_Py_ctype_toupper", ← symAddr "_Py_ascii_whitespace")
  for i in [0:256] do
    let c := Char.ofNat i
    let a := i < 128
    let k := (if a && c.isLower then 1 else 0) + (if a && c.isUpper then 2 else 0) + (if a && c.isDigit then 4 else 0)
      + (if a && (c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')) then 8 else 0) + (if i == 32 || (9 ≤ i && i ≤ 13) then 16 else 0)
    poke32 (tab + i.toUSize * 4) k.toUInt32
    poke8 (low + i.toUSize) (if a then c.toLower.toNat.toUInt8 else i.toUInt8)
    poke8 (up + i.toUSize) (if a then c.toUpper.toNat.toUInt8 else i.toUInt8)
    if a then poke8 (space + i.toUSize) (if (9 ≤ i && i ≤ 13) || (28 ≤ i && i ≤ 32) then 1 else 0)
  fillRuntime
  for h in ← startHooks.get do h

underscored coreNames "_Py_Dealloc"

/-- Static types made ready since a module was last loaded, without a dictionary or a list of weak references. -/
initialize readied : Cell (Array (USize × U)) ← mkCell #[]
/-- Cython writes `tp_dictoffset` and `tp_weaklistoffset` after `PyType_Ready`, when the module is loaded. -/
def settleTypes : BaseIO Unit := do
  for (t, r) in ← readied.modifyGet fun a => (a, #[]) do
    let dict := (← peek (t + Off.ty.tp_dictoffset)) != 0
    let weak := (← peek (t + Off.ty.tp_weaklistoffset)) != 0
    modCls r fun cd => { cd with hasDict := cd.hasDict || dict, hasWeak := cd.hasWeak || weak }

end LeanPython.VM.Capi
