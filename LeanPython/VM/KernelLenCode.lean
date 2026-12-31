/- Made by `tools/native_len.py`: do not edit. `lenOne` for a list, as Lean writes it in C (`.lake/build/ir/LeanPython/VM/Builtins.c`), and the functions of `lean.h` that it calls: the syntax tree of clang, as data. `docs/native-length.md`.
The function: SHA-256 ba09d664d72fdf0c993d7feaa6ab462c79f10db231a94c6f95fd3109ce99bc41, its variables without their numbers. `lean.h`: f996ee1ef856c03e969ecf9563c4012c565e322df61f3636d3e58bdb1ae18cd5. -/
import LeanPython.VM.KernelC
set_option autoImplicit false
namespace LeanPython.VM.Kernel.C

/-- The functions that are compiled elsewhere have the numbers from here on. -/
abbrev ext : Nat := 100
/-- `lean_dec_ref_cold`. -/
abbrev lean_dec_ref_cold' : Nat := ext + 0
/-- `lean_free_object`. -/
abbrev lean_free_object' : Nat := ext + 1
/-- `lean_inc_ref_huge_n`. -/
abbrev lean_inc_ref_huge_n' : Nat := ext + 2
/-- `lean_big_size_t_to_int`. -/
abbrev lean_big_size_t_to_int' : Nat := ext + 3
/-- `lp_lent_in`. -/
abbrev lp_lent_in' : Nat := ext + 4
/-- `lean_alloc_ctor`. -/
abbrev lean_alloc_ctor' : Nat := ext + 5

/-- `lean_is_scalar`. -/
abbrev lean_is_scalar : Nat := 0
def lean_is_scalar.code : Fn := ⟨[0], (.cons (.ret (.bin .eq (.int 64 false) (.bin .and (.int 64 false) (.cast (.int 64 false) (.var 0)) (.cast (.int 64 false) (.lit 1))) (.cast (.int 64 false) (.lit 1)))) .nil)⟩

/-- `lean_unbox`. -/
abbrev lean_unbox : Nat := 1
def lean_unbox.code : Fn := ⟨[0], (.cons (.ret (.bin .shr (.int 64 false) (.cast (.int 64 false) (.var 0)) (.lit 1))) .nil)⟩

/-- `lean_ptr_tag`. -/
abbrev lean_ptr_tag : Nat := 2
def lean_ptr_tag.code : Fn := ⟨[0], (.cons (.ret (.cast (.int 8 false) (.load (.int 8 false) (.field (.var 0) 7)))) .nil)⟩

/-- `lean_obj_tag`. -/
abbrev lean_obj_tag : Nat := 3
def lean_obj_tag.code : Fn := ⟨[0], (.cons (.ite (.call lean_is_scalar (.cons (.var 0) .nil)) (.cons (.ret (.cast (.int 32 false) (.call lean_unbox (.cons (.var 0) .nil)))) .nil) (.cons (.ret (.cast (.int 32 false) (.call lean_ptr_tag (.cons (.var 0) .nil)))) .nil)) .nil)⟩

/-- `lean_internal_get_rc`. -/
abbrev lean_internal_get_rc : Nat := 4
def lean_internal_get_rc.code : Fn := ⟨[0], (.cons (.ret (.load (.int 32 true) (.field (.var 0) 0))) .nil)⟩

/-- `lean_internal_sub_rc`. -/
abbrev lean_internal_sub_rc : Nat := 5
def lean_internal_sub_rc.code : Fn := ⟨[0, 1], (.cons (.store (.int 32 true) (.field (.var 0) 0) (.bin .sub (.int 32 true) (.load (.int 32 true) (.field (.var 0) 0)) (.var 1))) .nil)⟩

/-- `lean_dec_ref`. -/
abbrev lean_dec_ref : Nat := 6
def lean_dec_ref.code : Fn := ⟨[0], (.cons (.ite (.gt .lt (.int 32 true) (.call lean_internal_get_rc (.cons (.var 0) .nil)) (.lit 1)) (.cons (.eval (.call lean_internal_sub_rc (.cons (.var 0) (.cons (.lit 1) .nil)))) .nil) (.cons (.ite (.bin .ne (.int 32 true) (.call lean_internal_get_rc (.cons (.var 0) .nil)) (.lit 0)) (.cons (.eval (.call lean_dec_ref_cold' (.cons (.var 0) .nil))) .nil) .nil) .nil)) .nil)⟩

/-- `lean_to_ctor`. -/
abbrev lean_to_ctor : Nat := 7
def lean_to_ctor.code : Fn := ⟨[0], (.cons (.ret (.var 0)) .nil)⟩

/-- `lean_ctor_obj_cptr`. -/
abbrev lean_ctor_obj_cptr : Nat := 8
def lean_ctor_obj_cptr.code : Fn := ⟨[0], (.cons (.ret (.field (.call lean_to_ctor (.cons (.var 0) .nil)) 8)) .nil)⟩

/-- `lean_ctor_get`. -/
abbrev lean_ctor_get : Nat := 9
def lean_ctor_get.code : Fn := ⟨[0, 1], (.cons (.ret (.load .ptr (.elem (.call lean_ctor_obj_cptr (.cons (.var 0) .nil)) (.var 1)))) .nil)⟩

/-- `lean_is_st`. -/
abbrev lean_is_st : Nat := 10
def lean_is_st.code : Fn := ⟨[0], (.cons (.ret (.bool (.gt .lt (.int 32 true) (.call lean_internal_get_rc (.cons (.var 0) .nil)) (.lit 0)))) .nil)⟩

/-- `lean_is_exclusive`. -/
abbrev lean_is_exclusive : Nat := 11
def lean_is_exclusive.code : Fn := ⟨[0], (.cons (.ite (.cast (.int 64 true) (.call lean_is_st (.cons (.var 0) .nil))) (.cons (.ret (.bool (.bin .eq (.int 32 true) (.call lean_internal_get_rc (.cons (.var 0) .nil)) (.lit 1)))) .nil) (.cons (.ret (.bool (.lit 0))) .nil)) .nil)⟩

/-- `lean_internal_add_rc`. -/
abbrev lean_internal_add_rc : Nat := 12
def lean_internal_add_rc.code : Fn := ⟨[0, 1], (.cons (.store (.int 32 true) (.field (.var 0) 0) (.cast (.int 32 true) (.bin .add (.int 32 false) (.cast (.int 32 false) (.load (.int 32 true) (.field (.var 0) 0))) (.cast (.int 32 false) (.var 1))))) .nil)⟩

/-- `lean_is_unstuck_mt`. -/
abbrev lean_is_unstuck_mt : Nat := 13
def lean_is_unstuck_mt.code : Fn := ⟨[0], (.cons (.ret (.bool (.gt .lt (.int 32 false) (.cast (.int 32 false) (.call lean_internal_get_rc (.cons (.var 0) .nil))) (.cast (.int 32 false) (.bin .add (.int 32 true) (.bin .sub (.int 32 true) (.neg (.int 32 true) (.lit 2147483647)) (.lit 1)) (.lit 268435456)))))) .nil)⟩

/-- `lean_get_rc_mt_addr`. -/
abbrev lean_get_rc_mt_addr : Nat := 14
def lean_get_rc_mt_addr.code : Fn := ⟨[0], (.cons (.ret (.field (.var 0) 0)) .nil)⟩

/-- `lean_inc_ref_n`. -/
abbrev lean_inc_ref_n : Nat := 15
def lean_inc_ref_n.code : Fn := ⟨[0, 1], (.cons (.ite (.gt .lt (.int 64 false) (.var 1) (.cast (.int 64 false) (.lit 65536))) (.cons (.eval (.call lean_inc_ref_huge_n' (.cons (.var 0) (.cons (.var 1) .nil)))) (.cons .leave .nil)) .nil) (.cons (.ite (.cast (.int 64 true) (.call lean_is_st (.cons (.var 0) .nil))) (.cons (.eval (.call lean_internal_add_rc (.cons (.var 0) (.cons (.cast (.int 32 true) (.var 1)) .nil)))) .nil) (.cons (.ite (.call lean_is_unstuck_mt (.cons (.var 0) .nil)) (.cons (.eval (.fetchSub (.call lean_get_rc_mt_addr (.cons (.var 0) .nil)) (.cast (.int 32 true) (.var 1)))) .nil) .nil) .nil)) .nil))⟩

/-- `lean_inc_ref`. -/
abbrev lean_inc_ref : Nat := 16
def lean_inc_ref.code : Fn := ⟨[0], (.cons (.eval (.call lean_inc_ref_n (.cons (.var 0) (.cons (.cast (.int 64 false) (.lit 1)) .nil)))) .nil)⟩

/-- `lean_inc`. -/
abbrev lean_inc : Nat := 17
def lean_inc.code : Fn := ⟨[0], (.cons (.ite (.not (.call lean_is_scalar (.cons (.var 0) .nil))) (.cons (.eval (.call lean_inc_ref (.cons (.var 0) .nil))) .nil) .nil) .nil)⟩

/-- `lean_dec`. -/
abbrev lean_dec : Nat := 18
def lean_dec.code : Fn := ⟨[0], (.cons (.ite (.not (.call lean_is_scalar (.cons (.var 0) .nil))) (.cons (.eval (.call lean_dec_ref (.cons (.var 0) .nil))) .nil) .nil) .nil)⟩

/-- `lean_box`. -/
abbrev lean_box : Nat := 19
def lean_box.code : Fn := ⟨[0], (.cons (.ret (.cast .ptr (.bin .or (.int 64 false) (.bin .shl (.int 64 false) (.var 0) (.lit 1)) (.cast (.int 64 false) (.lit 1))))) .nil)⟩

/-- `lean_to_array`. -/
abbrev lean_to_array : Nat := 20
def lean_to_array.code : Fn := ⟨[0], (.cons (.ret (.var 0)) .nil)⟩

/-- `lean_array_size`. -/
abbrev lean_array_size : Nat := 21
def lean_array_size.code : Fn := ⟨[0], (.cons (.ret (.load (.int 64 false) (.field (.call lean_to_array (.cons (.var 0) .nil)) 8))) .nil)⟩

/-- `lean_array_get_size`. -/
abbrev lean_array_get_size : Nat := 22
def lean_array_get_size.code : Fn := ⟨[0], (.cons (.ret (.call lean_box (.cons (.call lean_array_size (.cons (.var 0) .nil)) .nil))) .nil)⟩

/-- `lean_nat_to_int`. -/
abbrev lean_nat_to_int : Nat := 23
def lean_nat_to_int.code : Fn := ⟨[0], (.cons (.ite (.call lean_is_scalar (.cons (.var 0) .nil)) (.cons (.set 1 (.call lean_unbox (.cons (.var 0) .nil))) (.cons (.ite (.bin .le (.int 64 false) (.var 1) (.cast (.int 64 false) (.cond (.bin .eq (.int 64 false) (.lit 8) (.cast (.int 64 false) (.lit 8))) (.lit 2147483647) (.bin .shr (.int 32 true) (.lit 2147483647) (.lit 1))))) (.cons (.ret (.var 0)) .nil) (.cons (.ret (.call lean_big_size_t_to_int' (.cons (.var 1) .nil))) .nil)) .nil)) (.cons (.ret (.var 0)) .nil)) .nil)⟩

/-- `lean_ctor_set_tag`. -/
abbrev lean_ctor_set_tag : Nat := 24
def lean_ctor_set_tag.code : Fn := ⟨[0, 1], (.cons (.store (.int 8 false) (.field (.var 0) 7) (.cast (.int 32 false) (.var 1))) .nil)⟩

/-- `lean_ctor_set`. -/
abbrev lean_ctor_set : Nat := 25
def lean_ctor_set.code : Fn := ⟨[0, 1, 2], (.cons (.store .ptr (.elem (.call lean_ctor_obj_cptr (.cons (.var 0) .nil)) (.var 1)) (.var 2)) .nil)⟩

/-- `lean_del_object`. -/
abbrev lean_del_object : Nat := 26
def lean_del_object.code : Fn := ⟨[0], (.cons (.ite (.not (.call lean_is_scalar (.cons (.var 0) .nil))) (.cons (.eval (.call lean_free_object' (.cons (.var 0) .nil))) .nil) .nil) .nil)⟩

/-- `lp_LeanPython_LeanPython_VM_lenOne`, where the tag is 12: the other cases are left out, a run that goes there has no result. -/
abbrev lenList : Nat := 27
def lenList.code : Fn := ⟨[0, 1], (.cons (.ite (.bin .eq (.int 32 false) (.call lean_obj_tag (.cons (.var 1) .nil)) (.lit 12)) (.cons (.eval (.call lean_dec_ref (.cons (.var 0) .nil))) (.cons (.set 2 (.call lean_ctor_get (.cons (.var 1) (.cons (.cast (.int 32 false) (.lit 0)) .nil)))) (.cons (.set 5 (.cast (.int 8 false) (.not (.call lean_is_exclusive (.cons (.var 1) .nil))))) (.cons (.ite (.bin .eq (.int 32 true) (.cast (.int 32 true) (.var 5)) (.lit 0)) (.cons (.set 3 (.var 1)) (.cons (.set 4 (.var 5)) (.cons (.goto 0) .nil))) (.cons (.eval (.call lean_inc (.cons (.var 2) .nil))) (.cons (.eval (.call lean_dec (.cons (.var 1) .nil))) (.cons (.set 3 (.call lean_box (.cons (.cast (.int 64 false) (.lit 0)) .nil))) (.cons (.set 4 (.var 5)) (.cons (.goto 0) .nil)))))) (.cons (.label 0 (.cons (.set 6 (.block (.cons (.set 9 (.var 2)) (.cons (.ite (.cast (.int 64 true) (.bin .and (.int 32 true) (.cast (.int 32 true) (.load (.int 8 false) (.field (.var 9) 6))) (.lit 1))) (.cons (.eval (.call lp_lent_in' (.cons (.cast (.int 64 false) (.var 9)) .nil))) .nil) .nil) (.cons (.set 10 (.load .ptr (.field (.var 9) 8))) (.cons (.eval (.call lean_inc (.cons (.var 10) .nil))) .nil)))) (.var 10))) (.cons (.eval (.call lean_dec (.cons (.var 2) .nil))) (.cons (.set 7 (.block (.cons (.set 11 (.var 6)) (.cons (.ite (.bin .eq .ptr (.var 11) .err) (.cons (.eval .unreachable) .nil) .nil) .nil)) (.var 11))) (.cons (.set 8 (.cast (.int 8 false) (.block .nil (.bin .eq .ptr (.var 7) .err)))) (.cons (.ite (.bin .eq (.int 32 true) (.cast (.int 32 true) (.var 8)) (.lit 0)) (.cons (.set 12 (.var 7)) (.cons (.set 13 (.call lean_array_get_size (.cons (.var 12) .nil))) (.cons (.eval (.call lean_dec (.cons (.var 12) .nil))) (.cons (.set 14 (.call lean_nat_to_int (.cons (.var 13) .nil))) (.cons (.ite (.bin .eq (.int 32 true) (.cast (.int 32 true) (.var 4)) (.lit 0)) (.cons (.eval (.call lean_ctor_set_tag (.cons (.var 3) (.cons (.cast (.int 8 false) (.lit 4)) .nil)))) (.cons (.eval (.call lean_ctor_set (.cons (.var 3) (.cons (.cast (.int 32 false) (.lit 0)) (.cons (.var 14) .nil))))) (.cons (.set 15 (.var 3)) (.cons (.goto 1) .nil)))) (.cons (.set 16 (.call lean_alloc_ctor' (.cons (.cast (.int 32 false) (.lit 4)) (.cons (.cast (.int 32 false) (.lit 1)) (.cons (.cast (.int 32 false) (.lit 0)) .nil))))) (.cons (.eval (.call lean_ctor_set (.cons (.var 16) (.cons (.cast (.int 32 false) (.lit 0)) (.cons (.var 14) .nil))))) (.cons (.set 15 (.var 16)) (.cons (.goto 1) .nil))))) (.cons (.label 1 (.cons (.set 17 (.block (.cons (.set 18 (.var 15)) (.cons (.ite (.bin .eq .ptr (.var 18) .err) (.cons (.eval .unreachable) .nil) .nil) .nil)) (.var 18))) (.cons (.ret (.var 17)) .nil))) .nil)))))) (.cons (.eval (.call lean_del_object (.cons (.var 3) .nil))) (.cons (.set 19 (.var 7)) (.cons (.ret (.var 19)) .nil)))) .nil)))))) .nil))))) .nil) (.cons (.eval .unreachable) .nil))⟩

/-- The functions, by their numbers. -/
def functions : Nat → Option Fn
  | 0 => some lean_is_scalar.code
  | 1 => some lean_unbox.code
  | 2 => some lean_ptr_tag.code
  | 3 => some lean_obj_tag.code
  | 4 => some lean_internal_get_rc.code
  | 5 => some lean_internal_sub_rc.code
  | 6 => some lean_dec_ref.code
  | 7 => some lean_to_ctor.code
  | 8 => some lean_ctor_obj_cptr.code
  | 9 => some lean_ctor_get.code
  | 10 => some lean_is_st.code
  | 11 => some lean_is_exclusive.code
  | 12 => some lean_internal_add_rc.code
  | 13 => some lean_is_unstuck_mt.code
  | 14 => some lean_get_rc_mt_addr.code
  | 15 => some lean_inc_ref_n.code
  | 16 => some lean_inc_ref.code
  | 17 => some lean_inc.code
  | 18 => some lean_dec.code
  | 19 => some lean_box.code
  | 20 => some lean_to_array.code
  | 21 => some lean_array_size.code
  | 22 => some lean_array_get_size.code
  | 23 => some lean_nat_to_int.code
  | 24 => some lean_ctor_set_tag.code
  | 25 => some lean_ctor_set.code
  | 26 => some lean_del_object.code
  | 27 => some lenList.code
  | _ => none
end LeanPython.VM.Kernel.C
