/- The C that runs for `len` of a list gives the word `m_size` of its array: `len_right`. The C is that of `KernelLenCode.lean`, its meaning that of `KernelC.lean`; `docs/native-length.md`.
Nothing of the program imports this file. -/
import LeanPython.VM.KernelLenCode
set_option autoImplicit false
namespace LeanPython.VM.Kernel.C

/-- The object `o` has the count `c`: positive, held by one thread; negative, by several; 0, for ever. -/
def Count (m : Mem) (o : BitVec 64) (c : BitVec 32) : Prop := m o 0 = some (.int (c.signExtend 64))
/-- What `m'` keeps of the object `p`: all but its count, and it has one. -/
def Kept (m m' : Mem) (p : BitVec 64) : Prop := (∀ k, k ≠ 0 → m' p k = m p k) ∧ ((∃ c, Count m p c) → ∃ c, Count m' p c)
theorem Kept.refl (m : Mem) (p : BitVec 64) : Kept m m p := ⟨fun _ _ => rfl, id⟩
theorem Kept.trans {m m' m'' : Mem} {p : BitVec 64} (a : Kept m m' p) (b : Kept m' m'' p) : Kept m m'' p := ⟨fun k h => (b.1 k h).trans (a.1 k h), b.2 ∘ a.2⟩

theorem low (c : BitVec 32) : (c.signExtend 64).setWidth 32 = c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_signExtend]
  have := c.isLt
  split <;> simp <;> omega
theorem wrap_count (c : BitVec 32) : wrap 32 true (c.signExtend 64) = c.signExtend 64 := by simp [wrap, low]
/-- Any integer of 32 bits is a count. -/
theorem wrap_is (n : BitVec 64) : wrap 32 true n = (n.setWidth 32).signExtend 64 := rfl

/-- One step into a function that has a body here. -/
theorem enter {out : Calls} {d f : Nat} {c : Fn} (is : functions f = some c) (args : List V) (m : Mem) : calls functions out (d + 1) f args m = c.run (calls functions out d) args m := by simp only [calls, is]
theorem away {out : Calls} {d f : Nat} (is : functions f = none) (args : List V) (m : Mem) : calls functions out (d + 1) f args m = out f args m := by simp only [calls, is]
/-- Runs the statements of a function, whose calls are given. -/
local macro "steps" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp [Fn.run, Ss.run, Ss.seek, S.run, E.run, Es.run, Env.of, Env.set, V.cast, V.isTrue, truth, $ts,*])

theorem sext_lt (a b : BitVec 32) : (a.signExtend 64).slt (b.signExtend 64) = a.slt b := by simp [BitVec.slt, BitVec.toInt_signExtend_of_le]
theorem sext_inj {a b : BitVec 32} : a.signExtend 64 = b.signExtend 64 ↔ a = b := by
  rw [← BitVec.toInt_inj, ← BitVec.toInt_inj]; simp [BitVec.toInt_signExtend_of_le]
theorem one_ext : (1 : BitVec 64) = (1 : BitVec 32).signExtend 64 := by decide
theorem zero_ext : (0 : BitVec 64) = (0 : BitVec 32).signExtend 64 := by decide

section
variable {out : Calls} {m : Mem} {o : BitVec 64} {c : BitVec 32} {d : Nat}

theorem run_get (h : Count m o c) : calls functions out (d + 1) lean_internal_get_rc [.ptr o 0] m = some (.int (c.signExtend 64), m) := by
  rw [enter rfl]; steps [lean_internal_get_rc.code, show m o 0 = _ from h, V.fits, wrap_count]
/-- One less than a count above 1: no overflow. -/
theorem less_one (more : (1#32).slt c = true) : c.signExtend 64 - 1#64 = (c - 1#32).signExtend 64 := by
  have lo : 1 < c.toInt := by simpa using BitVec.slt_iff_toInt_lt.1 more
  have hi := BitVec.toInt_lt (x := c)
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_sub, BitVec.toInt_sub, BitVec.toInt_signExtend_of_le (by decide)]
  rw [show (1#64).toInt = 1 from rfl, show (1#32).toInt = 1 from rfl, Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
theorem run_sub (h : Count m o c) (more : (1#32).slt c = true) : calls functions out (d + 1) lean_internal_sub_rc [.ptr o 0, .int 1#64] m = some (.void, m.set o 0 (.int ((c - 1#32).signExtend 64))) := by
  rw [enter rfl]
  steps [lean_internal_sub_rc.code, show m o 0 = _ from h, V.fits, wrap_count, Op.on, fit, less_one more]
theorem run_add (h : Count m o c) : calls functions out (d + 1) lean_internal_add_rc [.ptr o 0, .int 1#64] m = some (.void, m.set o 0 (.int ((c + 1#32).signExtend 64))) := by
  rw [enter rfl]
  have e : wrap 32 true (wrap 32 true (wrap 32 false (wrap 32 false (c.signExtend 64) + wrap 32 false 1#64))) = (c + 1#32).signExtend 64 := by
    simp only [wrap, low, ↓reduceIte, Bool.false_eq_true]
    congr 1; apply BitVec.eq_of_toNat_eq
    have := c.isLt
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  steps [lean_internal_add_rc.code, show m o 0 = _ from h, V.fits, wrap_count, Op.on, fit, e]
theorem run_scalar : calls functions out (d + 1) lean_is_scalar [.ptr o 0] m = some (truth (o &&& 1#64 == 1#64), m) := by
  rw [enter rfl]; steps [lean_is_scalar.code, Op.on, wrap]
theorem run_unbox : calls functions out (d + 1) lean_unbox [.ptr o 0] m = some (.int (o >>> 1), m) := by
  rw [enter rfl]; steps [lean_unbox.code, Op.on, wrap]
theorem run_box (n : BitVec 64) : calls functions out (d + 1) lean_box [.int n] m = some (.ptr (n <<< 1 ||| 1#64) 0, m) := by
  rw [enter rfl]; steps [lean_box.code, Op.on, wrap]
theorem run_st (h : Count m o c) : calls functions out (d + 2) lean_is_st [.ptr o 0] m = some (truth ((0#32).slt c), m) := by
  rw [enter rfl]; steps [lean_is_st.code, run_get h, Op.on, show (0#64).slt (c.signExtend 64) = (0#32).slt c from sext_lt 0#32 c]
theorem run_exclusive (h : Count m o c) : calls functions out (d + 3) lean_is_exclusive [.ptr o 0] m = some (truth (c == 1#32), m) := by
  rw [enter rfl]
  have e : (c.signExtend 64 = 1#64) ↔ c = 1#32 := sext_inj (b := 1#32)
  by_cases p : (0#32).slt c = true
  · steps [lean_is_exclusive.code, run_st h, run_get h, Op.on, p, wrap, e]
  · have : c ≠ 1#32 := fun q => p (q ▸ by decide)
    steps [lean_is_exclusive.code, run_st h, p, wrap, this]
theorem run_mt (h : Count m o c) : ∃ b, calls functions out (d + 2) lean_is_unstuck_mt [.ptr o 0] m = some (truth b, m) ∧ (b = true → c ≠ 0#32) ∧ (b = false → c ≠ 0xFFFFFFFF#32) := by
  rw [enter rfl]
  refine ⟨(2415919104#64).ult (wrap 32 false (c.signExtend 64)), ?_, fun h e => by subst e; revert h; decide, fun h e => by subst e; revert h; decide⟩
  steps [lean_is_unstuck_mt.code, run_get h, Op.on, show fit 32 true 18446744071562067969#64 = some (.int 18446744071562067969#64) from rfl, show fit 32 true 18446744071562067968#64 = some (.int 18446744071562067968#64) from rfl,
    show fit 32 true 18446744071830503424#64 = some (.int 18446744071830503424#64) from rfl, show wrap 32 false 18446744071830503424#64 = 2415919104#64 by decide]

/-- `lean_inc`: one more reference. The count is neither 1 nor -1 then: somebody else has the object too. -/
theorem run_inc (even : o &&& 1#64 = 0#64) (h : Count m o c) :
    ∃ m' c', calls functions out (d + 5) lean_inc [.ptr o 0] m = some (.void, m') ∧ Count m' o c' ∧ (c' ≠ 1#32 ∧ c' ≠ 0xFFFFFFFF#32) ∧ ∀ p k, ¬(p = o ∧ k = 0) → m' p k = m p k := by
  have sc := run_scalar (out := out) (m := m) (o := o) (d := d + 3)
  have go {m' : Mem} (h : calls functions out (d + 3) lean_inc_ref_n [.ptr o 0, .int 1#64] m = some (.void, m')) : calls functions out (d + 5) lean_inc [.ptr o 0] m = some (.void, m') := by
    have : calls functions out (d + 4) lean_inc_ref [.ptr o 0] m = some (.void, m') := by rw [enter rfl]; steps [lean_inc_ref.code, wrap, h]
    rw [enter rfl]; steps [lean_inc.code, sc, even, this]
  have st := run_st (out := out) (d := d) h
  obtain ⟨b, mt, nz, ns⟩ := run_mt (out := out) (d := d) h
  have written (e : BitVec 32) : Count (m.set o 0 (.int (e.signExtend 64))) o e ∧ ∀ p k, ¬(p = o ∧ k = 0) → m.set o 0 (.int (e.signExtend 64)) p k = m p k :=
    ⟨by simp [Count, Mem.set], fun p k q => by simp [Mem.set, q]⟩
  by_cases p : (0#32).slt c = true
  · refine ⟨_, c + 1#32, go (m' := m.set o 0 (.int ((c + 1#32).signExtend 64))) ?_, (written _).1, ⟨fun e => ?_, fun e => ?_⟩, (written _).2⟩
    · rw [enter rfl]; steps [lean_inc_ref_n.code, st, p, wrap, Op.on, run_add h]
    · have : c = 0#32 := by apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat e; have := c.isLt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega
      subst this; revert p; decide
    · have : c = 0xFFFFFFFE#32 := by apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat e; have := c.isLt; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *; omega
      subst this; revert p; decide
  · cases b with
    | true =>
      refine ⟨_, c - 1#32, go (m' := m.set o 0 (.int ((c - 1#32).signExtend 64))) ?_, (written _).1, ⟨fun e => ?_, fun e => ?_⟩, (written _).2⟩
      · rw [enter rfl]
        have ad : calls functions out (d + 2) lean_get_rc_mt_addr [.ptr o 0] m = some (.ptr o 0, m) := by rw [enter rfl]; steps [lean_get_rc_mt_addr.code]
        have e : wrap 32 true (c.signExtend 64 - 1#64) = (c - 1#32).signExtend 64 := by
          rw [wrap_is]; congr 1; apply BitVec.eq_of_toNat_eq
          have := congrArg BitVec.toNat (low c)
          simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat] at this ⊢; omega
        steps [lean_inc_ref_n.code, st, p, wrap, Op.on, mt, ad, show m o 0 = _ from h]
        exact congrArg (fun q => m.set o 0 (.int q)) (by simpa [wrap] using e)
      · have : c = 2#32 := by apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat e; have := c.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at *; omega
        subst this; exact p (by decide)
      · exact nz rfl (by apply BitVec.eq_of_toNat_eq; have := congrArg BitVec.toNat e; have := c.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at *; omega)
    | false =>
      refine ⟨m, c, go ?_, h, ⟨fun e => p (e ▸ by decide), ns rfl⟩, fun _ _ _ => rfl⟩
      rw [enter rfl]; steps [lean_inc_ref_n.code, st, p, wrap, Op.on, mt]

/-- `lean_dec_ref`: `P` is true of the memory after it, if it is where the count is only written, where nothing is done, and after `lean_dec_ref_cold`. -/
theorem run_dec_ref (h : Count m o c) {P : Mem → Prop} (ever : c = 0#32 → P m) (many : (1#32).slt c = true → P (m.set o 0 (.int ((c - 1#32).signExtend 64))))
    (cold : c ≠ 0#32 → ¬(1#32).slt c = true → ∃ v m', out lean_dec_ref_cold' [.ptr o 0] m = some (v, m') ∧ P m') :
    ∃ m', calls functions out (d + 2) lean_dec_ref [.ptr o 0] m = some (.void, m') ∧ P m' := by
  rw [enter rfl]
  have g := run_get (out := out) (d := d) h
  have lt : (1#64).slt (c.signExtend 64) = (1#32).slt c := sext_lt 1#32 c
  have e : (c.signExtend 64 = 0#64) ↔ c = 0#32 := sext_inj (b := 0#32)
  by_cases p : (1#32).slt c = true
  · exact ⟨_, by steps [lean_dec_ref.code, g, Op.on, lt, p, run_sub h p], many p⟩
  · by_cases z : c = 0#32
    · exact ⟨m, by steps [lean_dec_ref.code, g, Op.on, lt, p, e, z], ever z⟩
    · obtain ⟨v, m', eq, pm⟩ := cold z p
      exact ⟨m', by steps [lean_dec_ref.code, g, Op.on, lt, p, e, z, away (d := d) (f := lean_dec_ref_cold') rfl, eq], pm⟩
theorem run_dec (even : o &&& 1#64 = 0#64) {m' : Mem} (h : calls functions out (d + 1) lean_dec_ref [.ptr o 0] m = some (.void, m')) : calls functions out (d + 2) lean_dec [.ptr o 0] m = some (.void, m') := by
  rw [enter rfl]; steps [lean_dec.code, run_scalar, even, h]
/-- The tag, by which `lenOne` chooses its case. -/
theorem run_tag {t : BitVec 8} (even : o &&& 1#64 = 0#64) (h : m o 7 = some (.int (t.setWidth 64))) : calls functions out (d + 2) lean_obj_tag [.ptr o 0] m = some (.int (t.setWidth 64), m) := by
  have fits : ∀ t : BitVec 8, wrap 8 false (t.setWidth 64) = t.setWidth 64 ∧ wrap 32 false (t.setWidth 64) = t.setWidth 64 := by decide
  have a : calls functions out (d + 1) lean_ptr_tag [.ptr o 0] m = some (.int (t.setWidth 64), m) := by rw [enter rfl]; steps [lean_ptr_tag.code, h, V.fits, fits t]
  rw [enter rfl]; steps [lean_obj_tag.code, run_scalar (d := d), even, a, fits t]
theorem run_ctor_get {v : BitVec 64} (h : m o 8 = some (.ptr v 0)) : calls functions out (d + 3) lean_ctor_get [.ptr o 0, .int 0#64] m = some (.ptr v 0, m) := by
  have a : calls functions out (d + 1) lean_to_ctor [.ptr o 0] m = some (.ptr o 0, m) := by rw [enter rfl]; steps [lean_to_ctor.code]
  have b : calls functions out (d + 2) lean_ctor_obj_cptr [.ptr o 0] m = some (.ptr o 8, m) := by rw [enter rfl]; steps [lean_ctor_obj_cptr.code, a]
  rw [enter rfl]; steps [lean_ctor_get.code, b, h, V.fits]
theorem run_ctor_set {v : V} {i : BitVec 64} (h : m o 8 = some v) : calls functions out (d + 3) lean_ctor_set [.ptr o 0, .int 0#64, .ptr i 0] m = some (.void, m.set o 8 (.ptr i 0)) := by
  have a : calls functions out (d + 1) lean_to_ctor [.ptr o 0] m = some (.ptr o 0, m) := by rw [enter rfl]; steps [lean_to_ctor.code]
  have b : calls functions out (d + 2) lean_ctor_obj_cptr [.ptr o 0] m = some (.ptr o 8, m) := by rw [enter rfl]; steps [lean_ctor_obj_cptr.code, a]
  rw [enter rfl]; steps [lean_ctor_set.code, b, h]
theorem run_set_tag {v : V} (h : m o 7 = some v) : calls functions out (d + 1) lean_ctor_set_tag [.ptr o 0, .int 4#64] m = some (.void, m.set o 7 (.int 4#64)) := by
  rw [enter rfl]; steps [lean_ctor_set_tag.code, h, wrap]
theorem run_size {n : BitVec 64} (h : m o 8 = some (.int n)) : calls functions out (d + 3) lean_array_get_size [.ptr o 0] m = some (.ptr (n <<< 1 ||| 1#64) 0, m) := by
  have a : calls functions out (d + 1) lean_to_array [.ptr o 0] m = some (.ptr o 0, m) := by rw [enter rfl]; steps [lean_to_array.code]
  have b : calls functions out (d + 2) lean_array_size [.ptr o 0] m = some (.int n, m) := by rw [enter rfl]; steps [lean_array_size.code, a, h, V.fits, wrap]
  rw [enter rfl]; steps [lean_array_get_size.code, b, run_box (d := d + 1)]

/-- `lean_box`, then `lean_unbox`: the highest bit is lost. -/
theorem unbox (n : BitVec 64) : ((n <<< 1 ||| 1#64) >>> 1).toNat = n.toNat % 2 ^ 63 := by
  have e : n <<< 1 ||| 1#64 = n + n + 1#64 := by
    apply BitVec.eq_of_toNat_eq
    have := n.isLt
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_add, Nat.shiftLeft_eq, show (1#64).toNat = 1 from rfl,
      show n.toNat * 2 ^ 1 % 2 ^ 64 = 2 ^ 1 * (n.toNat % 2 ^ 63) by omega, ← Nat.two_pow_add_eq_or_of_lt (by decide)]; omega
  have := n.isLt
  rw [e, BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, Nat.shiftRight_eq_div_pow, show (1#64).toNat = 1 from rfl]; omega
theorem odd (n : BitVec 64) : (n <<< 1 ||| 1#64) &&& 1#64 = 1#64 := by
  ext i h; simp only [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_one]; by_cases i = 0 <;> simp [*]
/-- What `lean_nat_to_int` does of the size: it stays, or `lean_big_size_t_to_int` makes an object. -/
theorem run_to_int (n : BitVec 64) {v : V} {m' : Mem} (big : ¬n.toNat % 2 ^ 63 < 2 ^ 31 → out lean_big_size_t_to_int' [.int ((n <<< 1 ||| 1#64) >>> 1)] m = some (v, m')) :
    calls functions out (d + 2) lean_nat_to_int [.ptr (n <<< 1 ||| 1#64) 0] m = if n.toNat % 2 ^ 63 < 2 ^ 31 then some (.ptr (n <<< 1 ||| 1#64) 0, m) else some (v, m') := by
  rw [enter rfl]
  have le : (((n <<< 1 ||| 1#64) >>> 1).ule 2147483647#64 = true) ↔ n.toNat % 2 ^ 63 < 2 ^ 31 := by
    have u := unbox n
    rw [BitVec.ule_eq_decide, decide_eq_true_iff]
    generalize ((n <<< 1 ||| 1#64) >>> 1).toNat = k at u ⊢
    have : (2147483647#64).toNat = 2147483647 := rfl
    omega
  have sc := run_scalar (out := out) (m := m) (o := n <<< 1 ||| 1#64) (d := d)
  have ub := run_unbox (out := out) (m := m) (o := n <<< 1 ||| 1#64) (d := d)
  rw [odd] at sc
  have c : wrap 64 false 2147483647#64 = 2147483647#64 := by decide
  by_cases p : n.toNat % 2 ^ 63 < 2 ^ 31
  · have q := le.2 p
    generalize n <<< 1 ||| 1#64 = b at *
    steps [lean_nat_to_int.code, sc, ub, Op.on, c, q, p, show wrap 64 false 8#64 = 8#64 by decide]
  · have q := mt le.1 p
    have big := big p
    generalize n <<< 1 ||| 1#64 = b at *
    steps [lean_nat_to_int.code, sc, ub, Op.on, c, q, p, show wrap 64 false 8#64 = 8#64 by decide, away (d := d) (f := lean_big_size_t_to_int') rfl, big]
end

/-- **What `i` stands for, as `lean.h` reads an integer**: a small one, in the pointer; or what `Big` says of the object. -/
def Stands (Big : Mem → BitVec 64 → Nat → Prop) (m : Mem) (i : BitVec 64) (n : Nat) : Prop := (i &&& 1#64 = 1#64 ∧ ((i >>> 1).setWidth 32).toInt = n) ∨ (i &&& 1#64 = 0#64 ∧ Big m i n)
/-- The object `v` is `Value.int n`. -/
def IsInt (Big : Mem → BitVec 64 → Nat → Prop) (m : Mem) (v : V) (n : Nat) : Prop := ∃ p i, v = .ptr p 0 ∧ m p 7 = some (.int 4#64) ∧ m p 8 = some (.ptr i 0) ∧ Stands Big m i n

/-- Nothing stands there: an object can be made. -/
def Free (m : Mem) (i : BitVec 64) : Prop := i &&& 1#64 = 0#64 ∧ i ≠ 0 ∧ m i = fun _ => none
/-- What was free stays free. -/
def Less (m m' : Mem) : Prop := ∀ i, m i = (fun _ => none) → m' i = fun _ => none
/-- **The memory as the call finds it**: `x` is `Value.list` of the cell `r`, whose array is `a`, of `n` items. The counts may be any. `fn` is the function that `lenOne` was given. The object 0 stands for `leanpy_err_`.
`open_`: C code has no block for this list (the mark 1 of `Cell`). -/
structure Shape (m : Mem) (fn x r a : BitVec 64) (n : BitVec 64) : Prop where
  closure : ∃ c, Count m fn c
  value : ∃ c, Count m x c
  tag : m x 7 = some (.int 12#64)
  cell : m x 8 = some (.ptr r 0)
  held : ∃ c, Count m r c
  open_ : ∃ b : BitVec 8, m r 6 = some (.int (b.setWidth 64)) ∧ b &&& 1#8 = 0#8
  array : m r 8 = some (.ptr a 0)
  shared : ∃ c, Count m a c
  size : m a 8 = some (.int n)
  even : x &&& 1#64 = 0#64 ∧ r &&& 1#64 = 0#64 ∧ a &&& 1#64 = 0#64
  /-- Room for two small objects: the integer, and one for a number that no pointer holds. -/
  room : ∃ u v, u ≠ v ∧ Free m u ∧ Free m v
  apart : x ≠ 0 ∧ a ≠ 0 ∧ x ≠ r ∧ x ≠ a ∧ r ≠ a ∧ fn ≠ x ∧ fn ≠ r ∧ fn ≠ a

/-- **What is asked of the functions that are compiled elsewhere**, for a call that begins in `m0`. `lean_dec_ref_cold` runs where a count is 1 (the object ends), or negative (it is held by several threads). An object that something else holds stays, and is still counted. -/
structure Outside (out : Calls) (Big : Mem → BitVec 64 → Nat → Prop) (m0 : Mem) (fn x r a n : BitVec 64) : Prop where
  /-- The end of the function: it holds none of the three. -/
  function : ∀ c, Count m0 fn c → c ≠ 0#32 → ¬(1#32).slt c = true → ∃ v m', out lean_dec_ref_cold' [.ptr fn 0] m0 = some (v, m') ∧ Less m0 m' ∧ ∀ p, p = x ∨ p = r ∨ p = a → m' p = m0 p
  /-- The end of the value: the cell stays if it has another reference, and its array with it. -/
  value : ∀ m c c', Count m x c → c ≠ 0#32 → ¬(1#32).slt c = true → m x 8 = some (.ptr r 0) → Count m r c' → c' ≠ 1#32 ∧ c' ≠ 0xFFFFFFFF#32 → ∃ v m', out lean_dec_ref_cold' [.ptr x 0] m = some (v, m') ∧ Less m m' ∧ Kept m m' r ∧ Kept m m' a
  /-- The end of the cell: the array stays if it has another reference; the value stays if this call alone has it. -/
  cell : ∀ m c c', Count m r c → c ≠ 0#32 → ¬(1#32).slt c = true → m r 8 = some (.ptr a 0) → Count m a c' → c' ≠ 1#32 ∧ c' ≠ 0xFFFFFFFF#32 → ∃ v m', out lean_dec_ref_cold' [.ptr r 0] m = some (v, m') ∧ Less m m' ∧ Kept m m' a ∧ (Count m0 x 1#32 → Kept m m' x)
  array : ∀ m c, Count m a c → m a 8 = some (.int n) → c ≠ 0#32 → ¬(1#32).slt c = true → ∃ v m', out lean_dec_ref_cold' [.ptr a 0] m = some (v, m') ∧ Less m m' ∧ (Count m0 x 1#32 → Kept m m' x)
  /-- A new object, for a number of `size_t`. -/
  number : ∀ m n, (∃ u, Free m u) → ∃ i m', out lean_big_size_t_to_int' [.int n] m = some (.ptr i 0, m') ∧ i &&& 1#64 = 0#64 ∧ m i = (fun _ => none) ∧ m' i 0 ≠ none ∧ (∀ p, p ≠ i → m' p = m p) ∧ Big m' i n.toNat
  /-- A new object, with room for one pointer (the allocator). -/
  room : ∀ m, (∃ u, Free m u) → ∃ p m' v, out lean_alloc_ctor' [.int 4#64, .int 1#64, .int 0#64] m = some (.ptr p 0, m') ∧ p ≠ 0 ∧ m p = (fun _ => none) ∧ m' p 7 = some (.int 4#64) ∧ m' p 8 = some v ∧ ∀ q, q ≠ p → m' q = m q
  /-- What an object stands for is told by its own words. -/
  same : ∀ m m' i n, m' i = m i → Big m i n → Big m' i n

theorem Count.of_kept {m m' : Mem} {p : BitVec 64} (k : Kept m m' p) (h : ∃ c, Count m p c) : ∃ c, Count m' p c := k.2 h
theorem Count.inj {m : Mem} {p : BitVec 64} {c c' : BitVec 32} (a : Count m p c) (b : Count m p c') : c = c' := sext_inj.1 (V.int.inj (Option.some.inj (a.symm.trans b)))
/-- A write in the count of another object, or of this one. -/
theorem kept_set (m : Mem) (o p : BitVec 64) (c : BitVec 32) : Kept m (m.set o 0 (.int (c.signExtend 64))) p := by
  refine ⟨fun k h => by simp [Mem.set, h], fun h => ?_⟩
  by_cases e : p = o
  · exact ⟨c, by simp [Count, Mem.set, e]⟩
  · obtain ⟨c', h⟩ := h; exact ⟨c', by simpa [Count, Mem.set, e] using h⟩
theorem less_set {m : Mem} {o : BitVec 64} {k : Nat} (h : m o k ≠ none) (v' : V) : Less m (m.set o k v') := fun i q => by
  have : i ≠ o := fun e => h (by rw [← e, q])
  funext k'; simp [Mem.set, this, q]
theorem less_inc {m m' : Mem} {o : BitVec 64} {c : BitVec 32} (h : Count m o c) (rest : ∀ p k, ¬(p = o ∧ k = 0) → m' p k = m p k) : Less m m' := fun i q => by
  have : i ≠ o := fun e => by unfold Count at h; rw [← e, q] at h; cases h
  funext k; rw [rest i k fun e => this e.1, q]
theorem kept_inc {m m' : Mem} {o : BitVec 64} {c : BitVec 32} (h : Count m' o c) (rest : ∀ p k, ¬(p = o ∧ k = 0) → m' p k = m p k) (p : BitVec 64) : Kept m m' p :=
  ⟨fun k z => rest p k fun q => z q.2, fun q => by
    by_cases e : p = o
    · exact ⟨c, e ▸ h⟩
    · obtain ⟨c', q⟩ := q; exact ⟨c', (rest p 0 fun q => e q.1).trans q⟩⟩

theorem mark_clear : ∀ b : BitVec 8, b &&& 1#8 = 0#8 → wrap 32 true (wrap 32 true (b.setWidth 64) &&& 1#64) = 0#64 ∧ wrap 8 false (b.setWidth 64) = b.setWidth 64 := by decide

section
variable {out : Calls} {Big : Mem → BitVec 64 → Nat → Prop} {m0 : Mem} {fn x r a n : BitVec 64} (O : Outside out Big m0 fn x r a n) (h : Shape m0 fn x r a n) (d : Nat)
include O

/-- `lean_nat_to_int` of the size: an integer that stands for it, in a memory where all that was there is still. -/
theorem number_made (short : n.toNat < 2 ^ 63) (m : Mem) (some_ : ∃ u, Free m u) : ∃ i m', calls functions out (d + 2) lean_nat_to_int [.ptr (n <<< 1 ||| 1#64) 0] m = some (.ptr i 0, m') ∧ Stands Big m' i n.toNat ∧
    (i &&& 1#64 = 1#64 ∧ m' = m ∨ i &&& 1#64 = 0#64 ∧ m i = (fun _ => none) ∧ m' i 0 ≠ none ∧ ∀ p, p ≠ i → m' p = m p) := by
  have e : n.toNat % 2 ^ 63 = n.toNat := Nat.mod_eq_of_lt short
  obtain ⟨i, m', run, even, new, has, rest, big⟩ := O.number m ((n <<< 1 ||| 1#64) >>> 1) some_
  have run := run_to_int (out := out) (d := d) n (v := .ptr i 0) (m' := m') (m := m) fun _ => run
  rw [unbox, e] at big
  rw [e] at run
  by_cases p : n.toNat < 2 ^ 31
  · refine ⟨_, m, by rw [run, ite_eq_left p], .inl ⟨odd n, ?_⟩, .inl ⟨odd n, rfl⟩⟩
    have t : (((n <<< 1 ||| 1#64) >>> 1).setWidth 32).toNat = n.toNat := by rw [BitVec.toNat_setWidth, unbox]; omega
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), t]
  · exact ⟨i, m', by rw [run, ite_eq_right p], .inr ⟨even, big⟩, .inr ⟨even, new, has, rest⟩⟩

include h
/-- **The C of `len` gives the size of the list**: for any counts and any size under 2^63 it comes to an end, reads nothing that is not there, and gives a `Value.int` that stands for the word `m_size` of the array. -/
theorem len_right (short : n.toNat < 2 ^ 63) : ∃ v m', calls functions out (d + 8) lenList [.ptr fn 0, .ptr x 0] m0 = some (v, m') ∧ IsInt Big m' v n.toNat := by
  obtain ⟨evenX, evenR, evenA⟩ := h.even
  obtain ⟨x0, a0, xr, xa, ra, fx, fr, fa⟩ := h.apart
  obtain ⟨cf, hf⟩ := h.closure
  obtain ⟨cx, hx⟩ := h.value
  obtain ⟨cr, hr⟩ := h.held
  obtain ⟨ca, ha⟩ := h.shared
  obtain ⟨b, hb, open_⟩ := h.open_
  -- the function is let go of
  obtain ⟨m1, run1, l1, k1⟩ := run_dec_ref (out := out) (d := d + 5) hf (P := fun m => Less m0 m ∧ ∀ p, p = x ∨ p = r ∨ p = a → m p = m0 p) (fun _ => ⟨fun _ => id, fun _ _ => rfl⟩)
    (fun _ => ⟨less_set (by rw [hf]; nofun) _, fun p q => by
      have : p ≠ fn := by rcases q with rfl | rfl | rfl <;> exact Ne.symm ‹_›
      funext k; simp [Mem.set, this]⟩) (O.function cf hf)
  have kx := k1 x (.inl rfl); have kr := k1 r (.inr (.inl rfl)); have ka := k1 a (.inr (.inr rfl))
  have hx1 : Count m1 x cx := by unfold Count; rw [kx]; exact hx
  have hr1 : Count m1 r cr := by unfold Count; rw [kr]; exact hr
  have ha1 : Count m1 a ca := by unfold Count; rw [ka]; exact ha
  have run2 : calls functions out (d + 7) lean_ctor_get [.ptr x 0, .int 0#64] m1 = some (.ptr r 0, m1) := run_ctor_get (d := d + 4) (by rw [kx]; exact h.cell)
  have run3 : calls functions out (d + 7) lean_is_exclusive [.ptr x 0] m1 = some (truth (cx == 1#32), m1) := run_exclusive (d := d + 4) hx1
  obtain ⟨mark, narrow⟩ := mark_clear b open_
  obtain ⟨u, v, uv, ⟨evenU, u0, freeU⟩, evenV, v0, freeV⟩ := h.room
  -- from the read of the cell to the integer, from any memory where the cell and the array are what they were
  have mid (m2 : Mem) (l2 : Less m1 m2) (Kr : Kept m1 m2 r) (Ka : Kept m1 m2 a) : ∃ m3 m4 m5 i m6, calls functions out (d + 7) lean_inc [.ptr a 0] m2 = some (.void, m3) ∧ calls functions out (d + 7) lean_dec [.ptr r 0] m3 = some (.void, m4) ∧
      calls functions out (d + 7) lean_array_get_size [.ptr a 0] m4 = some (.ptr (n <<< 1 ||| 1#64) 0, m4) ∧ calls functions out (d + 7) lean_dec [.ptr a 0] m4 = some (.void, m5) ∧
      calls functions out (d + 7) lean_nat_to_int [.ptr (n <<< 1 ||| 1#64) 0] m5 = some (.ptr i 0, m6) ∧ Stands Big m6 i n.toNat ∧ (Count m0 x 1#32 → m2 x 8 ≠ none → Kept m2 m6 x ∧ i ≠ x) ∧
      (i &&& 1#64 = 0#64 → m6 i 0 ≠ none) ∧ ∃ u, Free m6 u := by
    obtain ⟨c2, h2⟩ := Kr.2 ⟨_, hr1⟩
    obtain ⟨e2, g2⟩ := Ka.2 ⟨_, ha1⟩
    obtain ⟨m3, e3, run4, g3, not1, rest3⟩ := run_inc (out := out) (d := d + 2) evenA g2
    have h3 : Count m3 r c2 := (rest3 r 0 fun q => ra q.1).trans h2
    have l3 := less_inc g2 rest3
    obtain ⟨m4, run5, l4, k4a, k4x⟩ := run_dec_ref (out := out) (d := d + 4) h3 (P := fun m => Less m3 m ∧ Kept m3 m a ∧ (Count m0 x 1#32 → Kept m3 m x)) (fun _ => ⟨fun _ => id, .refl .., fun _ => .refl ..⟩) (fun _ => ⟨less_set (by rw [h3]; nofun) _, kept_set .., fun _ => kept_set ..⟩)
      fun nz p => O.cell m3 c2 e3 h3 nz p (by rw [rest3 r 8 (by simp), Kr.1 8 (by decide), kr]; exact h.array) g3 not1
    obtain ⟨e4, g4⟩ := k4a.2 ⟨_, g3⟩
    have size : m4 a 8 = some (.int n) := by rw [k4a.1 8 (by decide), rest3 a 8 (by simp), Ka.1 8 (by decide), ka]; exact h.size
    obtain ⟨m5, run7, l5, k5⟩ := run_dec_ref (out := out) (d := d + 4) g4 (P := fun m => Less m4 m ∧ (Count m0 x 1#32 → Kept m4 m x)) (fun _ => ⟨fun _ => id, fun _ => .refl ..⟩) (fun _ => ⟨less_set (by rw [g4]; nofun) _, fun _ => kept_set ..⟩) fun nz p => O.array m4 e4 g4 size nz p
    have far {i} (q : m0 i = fun _ => none) := l5 i (l4 i (l3 i (l2 i (l1 i q))))
    obtain ⟨i, m6, run8, stands, made⟩ := number_made O (d + 5) short m5 ⟨u, evenU, u0, far freeU⟩
    refine ⟨m3, m4, m5, i, m6, run4, run_dec evenR run5, run_size (d := d + 4) size, run_dec evenA run7, run8, stands, fun one there => ?_, ?_, ?_⟩
    · have k : Kept m2 m5 x := ((kept_inc g3 rest3 x).trans (k4x one)).trans (k5 one)
      have there : m5 x 8 ≠ none := by rw [k.1 8 (by decide)]; exact there
      rcases made with ⟨odd, rfl⟩ | ⟨-, new, -, rest⟩
      · exact ⟨k, fun e => by rw [e, evenX] at odd; exact absurd odd (by decide)⟩
      · have ne : i ≠ x := fun e => there (by rw [← e, new])
        exact ⟨⟨fun q z => (congrFun (rest x ne.symm) q).trans (k.1 q z), fun q => by obtain ⟨c, q⟩ := k.2 q; exact ⟨c, by unfold Count; rw [rest x ne.symm]; exact q⟩⟩, ne⟩
    · rcases made with ⟨odd, -⟩ | ⟨-, -, has, -⟩
      · exact fun e => absurd (e ▸ odd) (by decide)
      · exact fun _ => has
    · rcases made with ⟨-, rfl⟩ | ⟨-, -, -, rest⟩
      · exact ⟨u, evenU, u0, far freeU⟩
      · by_cases q : u = i
        · exact ⟨v, evenV, v0, by rw [rest v (q ▸ uv.symm)]; exact far freeV⟩
        · exact ⟨u, evenU, u0, by rw [rest u q]; exact far freeU⟩
  have read6 {m2 : Mem} (Kr : Kept m1 m2 r) : m2 r 6 = some (.int (b.setWidth 64)) := by rw [Kr.1 6 (by decide), kr]; exact hb
  have read8 {m2 : Mem} (Kr : Kept m1 m2 r) : m2 r 8 = some (.ptr a 0) := by rw [Kr.1 8 (by decide), kr]; exact h.array
  have w : wrap 8 false 0#64 = 0#64 ∧ wrap 32 true 0#64 = 0#64 ∧ wrap 32 false 0#64 = 0#64 ∧ wrap 64 false 0#64 = 0#64 ∧ wrap 64 true 0#64 = 0#64 := by decide
  have a0 : a ≠ 0#64 := a0
  have x0 : x ≠ 0#64 := x0
  have w1 : wrap 32 false 1#64 = 1#64 := by decide
  have w4 : wrap 32 false 4#64 = 4#64 := by decide
  have w5 : wrap 8 false 4#64 = 4#64 := by decide
  have w6 : wrap 8 false 1#64 = 1#64 := by decide
  have w7 : wrap 32 true 1#64 = 1#64 := by decide
  have w8 : wrap 32 false 12#64 = 12#64 := by decide
  have run0 : calls functions out (d + 7) lean_obj_tag [.ptr x 0] m0 = some (.int 12#64, m0) := run_tag (t := 12#8) (d := d + 5) evenX h.tag
  rw [enter rfl]
  by_cases alone : cx = 1#32
  · -- the value is held by this call alone: it becomes the integer
    subst alone
    obtain ⟨m3, m4, m5, i, m6, run4, run5, run6, run7, run8, stands, keeps, has, -⟩ := mid m1 (fun _ => id) (.refl ..) (.refl ..)
    obtain ⟨k6, ix⟩ := keeps hx (by rw [kx, h.cell]; nofun)
    have t7 : m6 x 7 = some (.int 12#64) := by rw [k6.1 7 (by decide), kx]; exact h.tag
    have t8 : (m6.set x 7 (.int 4#64)) x 8 = some (.ptr r 0) := by simp only [Mem.set, k6.1 8 (by decide), kx]; simpa using h.cell
    refine ⟨.ptr x 0, (m6.set x 7 (.int 4#64)).set x 8 (.ptr i 0), ?_, x, i, rfl, by simp [Mem.set], by simp [Mem.set], ?_⟩
    · steps [lenList.code, run0, w8, run1, run2, run3, read6 (.refl ..), read8 (.refl ..), mark, narrow, V.fits, run4, run5, run6, run7, run8, Op.on, w, w5, a0, x0, run_set_tag (d := d + 6) t7, run_ctor_set (d := d + 4) t8]
    · exact stands.imp id fun ⟨e, big⟩ => ⟨e, O.same _ _ _ _ (by funext k; simp [Mem.set, ix]) big⟩
  · -- somebody else holds it: the cell is held once more before the value is given back, and the integer is a new object
    obtain ⟨m1', c', run4', g1, not1, rest1⟩ := run_inc (out := out) (d := d + 2) evenR hr1
    have hx2 : Count m1' x cx := (rest1 x 0 fun q => xr q.1).trans hx1
    obtain ⟨m2, run5', l2, k2r, k2a⟩ := run_dec_ref (out := out) (d := d + 4) hx2 (P := fun m => Less m1' m ∧ Kept m1' m r ∧ Kept m1' m a) (fun _ => ⟨fun _ => id, .refl .., .refl ..⟩) (fun _ => ⟨less_set (by rw [hx2]; nofun) _, kept_set .., kept_set ..⟩)
      fun nz p => O.value m1' cx c' hx2 nz p (by rw [rest1 x 8 (by simp), kx]; exact h.cell) g1 not1
    have Kr : Kept m1 m2 r := (kept_inc g1 rest1 r).trans k2r
    have Ka : Kept m1 m2 a := (kept_inc g1 rest1 a).trans k2a
    obtain ⟨m3, m4, m5, i, m6, run4, run5, run6, run7, run8, stands, -, has, left⟩ := mid m2 (fun i q => l2 i (less_inc hr1 rest1 i q)) Kr Ka
    obtain ⟨p, m7, v, run9, p0, new, tag, word, rest⟩ := O.room m6 left
    have p0 : p ≠ 0#64 := p0
    refine ⟨.ptr p 0, m7.set p 8 (.ptr i 0), ?_, p, i, rfl, by simp [Mem.set, tag], by simp [Mem.set], ?_⟩
    · steps [lenList.code, run0, w8, run1, run2, run3, alone, run4', run_dec (d := d + 5) evenX run5', run_box (d := d + 6), read6 Kr, read8 Kr, mark, narrow, V.fits, run4, run5, run6, run7, run8, Op.on, w, w1, w4, w6, w7, a0, p0,
        away (d := d + 6) (f := lean_alloc_ctor') rfl, run9, run_ctor_set (d := d + 4) word]
    · refine stands.imp id fun ⟨e, big⟩ => ⟨e, ?_⟩
      have ip : i ≠ p := fun q => has e (by rw [q, new])
      exact O.same _ _ _ _ (by funext k; simp [Mem.set, ip, rest i ip]) big
end

-- ------------------------------------------------------------
-- A runtime where the contracts are true
-- ------------------------------------------------------------

/-- An object more, or one less. -/
def Mem.obj (m : Mem) (o : BitVec 64) (f : Nat → Option V) : Mem := fun p => if p = o then f else m p
/-- **`lean_dec`**, with what it frees: an object whose count comes to 0, and then one reference less for what its word at 8 leads to (`n` such steps at most). A count under 0 is that of an object of several threads. -/
def give : Nat → BitVec 64 → Mem → Mem
  | 0, _, m => m
  | n + 1, o, m => match m o 0 with
    | some (.int c) =>
      if c = 0#64 then m else if (1#64).slt c = true then m.set o 0 (.int (wrap 32 true (c - 1#64)))
      else if c = 1#64 ∨ c = (0xFFFFFFFF#32).signExtend 64 then match m o 8 with
        | some (.ptr p _) => if p &&& 1#64 = 0#64 then give n p (m.obj o fun _ => none) else m.obj o fun _ => none
        | _ => m.obj o fun _ => none
      else m.set o 0 (.int (wrap 32 true (c + 1#64)))
    | _ => m
/-- The functions of the other files: the end of an object, a number of `size_t` in an object, a new object. `u`, `v`: where the allocator puts them. -/
def runtime (u v : Mem → BitVec 64) : Calls := fun f args m => match f, args with
  | 100, [.ptr o 0] => some (.void, give 3 o m)
  | 103, [.int n] => some (.ptr (u m) 0, m.obj (u m) fun k => if k = 0 then some (.int 1) else if k = 8 then some (.int n) else none)
  | 105, [.int t, .int _, .int _] => some (.ptr (v m) 0, m.obj (v m) fun k => if k = 0 then some (.int 1) else if k = 7 then some (.int t) else if k = 8 then some (.int 0) else none)
  | _, _ => none
/-- Its big numbers. -/
def big (m : Mem) (i : BitVec 64) (n : Nat) : Prop := ∃ b : BitVec 64, m i 8 = some (.int b) ∧ b.toNat = n

theorem give_kept {m : Mem} {o : BitVec 64} {c : BitVec 32} {n : Nat} (h : Count m o c) (more : c ≠ 1#32 ∧ c ≠ 0xFFFFFFFF#32) :
    Less m (give (n + 1) o m) ∧ Kept m (give (n + 1) o m) o ∧ ∀ p, p ≠ o → give (n + 1) o m p = m p := by
  have e1 : ¬(c.signExtend 64 = 1#64) := fun e => more.1 (sext_inj (b := 1#32) |>.1 e)
  have e2 : ¬(c.signExtend 64 = (0xFFFFFFFF#32).signExtend 64) := fun e => more.2 (sext_inj.1 e)
  have there : m o 0 ≠ none := by rw [h]; nofun
  have other (v : V) (p : BitVec 64) (q : p ≠ o) : m.set o 0 v p = m p := by funext k; simp [Mem.set, q]
  unfold give; rw [h]
  dsimp only
  split
  · exact ⟨fun _ => id, .refl .., fun _ _ => rfl⟩
  · split
    · rw [wrap_is]; exact ⟨less_set there _, kept_set .., other _⟩
    · rw [ite_eq_right (not_or.2 ⟨e1, e2⟩), wrap_is]; exact ⟨less_set there _, kept_set .., other _⟩
theorem less_gone (m : Mem) (o : BitVec 64) : Less m (m.obj o fun _ => none) := fun i q => by unfold Mem.obj; split <;> simp [q]
/-- The end of `o`, that leads to `p`, which somebody else has too: `p` stays, and all the rest. -/
theorem give_ends {m : Mem} {o p : BitVec 64} {c c' : BitVec 32} {n : Nat} (h : Count m o c) (nz : c ≠ 0#32) (few : ¬(1#32).slt c = true) (at_ : m o 8 = some (.ptr p 0)) (ne : p ≠ o) (h' : Count m p c') (more : c' ≠ 1#32 ∧ c' ≠ 0xFFFFFFFF#32) :
    Less m (give (n + 2) o m) ∧ Kept m (give (n + 2) o m) p ∧ ∀ q, q ≠ o → q ≠ p → give (n + 2) o m q = m q := by
  have there : m o 0 ≠ none := by rw [h]; nofun
  rw [give, h]
  dsimp only
  have e0 : ¬(c.signExtend 64 = 0#64) := fun e => nz (sext_inj (b := 0#32) |>.1 e)
  have e1 : ¬((1#64).slt (c.signExtend 64) = true) := by rw [show (1#64).slt (c.signExtend 64) = (1#32).slt c from sext_lt 1#32 c]; exact few
  simp only [e0, e1, ↓reduceIte, Bool.false_eq_true]
  have gone (q : BitVec 64) (e : q ≠ o) : (m.obj o fun _ => none) q = m q := by simp [Mem.obj, e]
  split
  · rw [at_]; dsimp only
    split
    · obtain ⟨l, k, rest⟩ := give_kept (n := n) (m := m.obj o fun _ => none) (o := p) (c := c') (by unfold Count; rw [gone p ne]; exact h') more
      refine ⟨fun i q => l i (less_gone m o i q), ⟨fun j z => (k.1 j z).trans (by rw [gone p ne]), fun _ => k.2 ⟨c', by unfold Count; rw [gone p ne]; exact h'⟩⟩, fun q e e' => (rest q e').trans (gone q e)⟩
    · exact ⟨less_gone m o, ⟨fun j _ => by rw [gone p ne], fun q => by unfold Count; rw [gone p ne]; exact q⟩, fun q e _ => gone q e⟩
  · rw [wrap_is]; exact ⟨less_set there _, kept_set .., fun q e _ => by funext k; simp [Mem.set, e]⟩
/-- The end of an object that leads nowhere. -/
theorem give_last {m : Mem} {o : BitVec 64} {c : BitVec 32} {n : Nat} (h : Count m o c) (no : ∀ p k, m o 8 ≠ some (.ptr p k)) : Less m (give (n + 1) o m) ∧ ∀ q, q ≠ o → give (n + 1) o m q = m q := by
  have there : m o 0 ≠ none := by rw [h]; nofun
  have other (v : V) (p : BitVec 64) (q : p ≠ o) : m.set o 0 v p = m p := by funext k; simp [Mem.set, q]
  have gone : Less m (m.obj o fun _ => none) ∧ ∀ q, q ≠ o → (m.obj o fun _ => none) q = m q := ⟨less_gone m o, fun q e => by simp [Mem.obj, e]⟩
  rw [give, h]; dsimp only
  split
  · exact ⟨fun _ => id, fun _ _ => rfl⟩
  · split
    · exact ⟨less_set there _, other _⟩
    · split
      · split
        · next e => exact absurd e (no _ _)
        · exact gone
      · exact ⟨less_set there _, other _⟩

/-- **The contracts are true of this runtime**, where the function that `lenOne` was given leads nowhere. -/
theorem outside_runtime {u v : Mem → BitVec 64} (fu : ∀ m, (∃ i, Free m i) → Free m (u m)) (fv : ∀ m, (∃ i, Free m i) → Free m (v m)) {m0 : Mem} {fn x r a n : BitVec 64} (h : Shape m0 fn x r a n) (no : ∀ p k, m0 fn 8 ≠ some (.ptr p k)) :
    Outside (runtime u v) big m0 fn x r a n := by
  obtain ⟨x0, a0, xr, xa, ra, fx, fr, fa⟩ := h.apart
  have same {m m' : Mem} {p : BitVec 64} (e : m' p = m p) : Kept m m' p := ⟨fun _ _ => by rw [e], fun q => by unfold Count; rw [e]; exact q⟩
  exact {
    function := fun c h _ _ => by
      obtain ⟨l, rest⟩ := give_last (n := 2) h no
      exact ⟨_, _, rfl, l, fun p q => rest p (by rcases q with rfl | rfl | rfl <;> exact Ne.symm ‹_›)⟩
    value := fun m c c' h nz few at_ h' more => by
      obtain ⟨l, k, rest⟩ := give_ends (n := 1) h nz few at_ xr.symm h' more
      exact ⟨_, _, rfl, l, k, same (rest a xa.symm ra.symm)⟩
    cell := fun m c c' h nz few at_ h' more => by
      obtain ⟨l, k, rest⟩ := give_ends (n := 1) h nz few at_ ra.symm h' more
      exact ⟨_, _, rfl, l, k, fun _ => same (rest x xr xa)⟩
    array := fun m c h at_ _ _ => by
      obtain ⟨l, rest⟩ := give_last (n := 2) h (by rw [at_]; nofun)
      exact ⟨_, _, rfl, l, fun _ => same (rest x xa)⟩
    number := fun m n f => by
      obtain ⟨even, _, new⟩ := fu m f
      exact ⟨_, _, rfl, even, new, by simp [Mem.obj], fun p q => by simp [Mem.obj, q], n, by simp [Mem.obj], rfl⟩
    room := fun m f => by
      obtain ⟨_, nz, new⟩ := fv m f
      exact ⟨_, _, _, rfl, nz, new, by simp [Mem.obj], by simp [Mem.obj]; rfl, fun p q => by simp [Mem.obj, q]⟩
    same := fun m m' i n e ⟨b, h, z⟩ => ⟨b, by rw [e]; exact h, z⟩ }
end LeanPython.VM.Kernel.C
