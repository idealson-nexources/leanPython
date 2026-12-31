/- `docs/native-length.md`: the C of `len` run on memories, and what altered C gives. -/
import LeanPython.VM.KernelLenCall
set_option autoImplicit false
namespace LeanPythonTest.NativeLen
open LeanPython.VM.Kernel LeanPython.VM.Kernel.C LeanPython.VM.Kernel.Model

/-- What the integer that is given stands for: read as `lean.h` reads it. `none`: no result, or no integer. -/
def number : Option (V × Mem) → Option Int
  | some (.ptr p 0, m) => if m p 7 = some (.int 4#64) then match m p 8 with
    | some (.ptr i 0) => if i &&& 1#64 = 1#64 then some ((i >>> 1).setWidth 32).toInt else match m i 8 with
      | some (.int b) => some b.toNat
      | _ => none
    | _ => none
    else none
  | _ => none
/-- The allocator gives 10 for a number and 12 for a value. -/
def out : Calls := runtime (fun _ => 10) (fun _ => 12)
def ask (fs : Nat → Option Fn) (m : Mem) : Option Int := number (calls fs out 8 lenList [.ptr 2 0, .ptr 4 0] m)

-- counts: 0 for ever, 1 alone, 2 shared, -1 and -2 of several threads
def counts : List (BitVec 32) := [0, 1, 2, -1, -2]
def sizes : List (BitVec 64) := [0, 1, 2, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32, 2 ^ 63 - 1]
#guard counts.all fun cf => counts.all fun cx => counts.all fun cr => counts.all fun ca => sizes.all fun n => ask functions (memory cf cx cr ca n) == some (n.toNat : Int)
example : ask functions (memory 1 1 1 1 3) = some 3 := by decide

/-- What `tests/native/len.c` prints for the same call. -/
def line (cf cx cr ca : BitVec 32) (n : BitVec 64) : String :=
  let r := calls functions out 8 lenList [.ptr 2 0, .ptr 4 0] (memory cf cx cr ca n)
  let count (name : String) (o : BitVec 64) := match r with
    | some (_, m) => match m o 0 with
      | some (.int c) => s!" {name} {c.toInt}"
      | _ => s!" {name} -"
    | none => ""
  s!"{cf.toInt} {cx.toInt} {cr.toInt} {ca.toInt} {n.toNat}: {(number r).getD (-1)}{count "x" 4}{count "r" 6}{count "a" 8}"
def table : List String :=
  (counts.flatMap fun cf => counts.flatMap fun cx => counts.flatMap fun cr => counts.map fun ca => line cf cx cr ca 3) ++
    [(1, 1, 1, 1), (2, 2, 1, 1), (1, 1, 2, 1), (0, 0, 0, 0)].flatMap fun (cf, cx, cr, ca) => ([0, 1, 2, 5, 99, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 61, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 5, 2 ^ 64 - 1] : List (BitVec 64)).map (line cf cx cr ca)
#guard "\n".intercalate table ++ "\n" == include_str "../tests/native/len.out"

-- **a size that `lean_box` does not hold: the bound of `len_right` is needed**
set_option maxRecDepth 4000 in
theorem out_of_range : ask functions (memory 1 1 1 1 (2 ^ 63)) = some 0 ∧ ask functions (memory 1 1 1 1 (2 ^ 63 + 5)) = some 5 := by decide

/-- One word is another. -/
def put (m : Mem) (o : BitVec 64) (k : Nat) (v : Option V) : Mem := fun p j => if p = o ∧ j = k then v else m p j
-- **an object that is no list**: another tag goes to another case; a cell whose content is no array has no size at 8
theorem no_list : ask functions (put (memory 1 1 1 1 3) 4 7 (some (.int 13))) = none ∧ ask functions (put (memory 1 1 1 1 3) 8 8 (some (.ptr 20 0))) = none ∧ ask functions (put (memory 1 1 1 1 3) 8 8 none) = none := by decide

/-- Other C: the function `i` is `c`. -/
def altered (i : Nat) (c : Fn) : Nat → Option Fn := fun j => if j = i then some c else functions j
/-- `m_capacity`, 8 bytes further than `m_size`. -/
def further : Fn := ⟨[0], .cons (.ret (.load (.int 64 false) (.field (.call lean_to_array (.cons (.var 0) .nil)) 16))) .nil⟩
/-- No reference is taken. -/
def nothing : Fn := ⟨[0], .nil⟩
mutual
/-- `lean_dec(a)` before `n = lean_array_get_size(a)`, where it came right after. -/
def early : S → S
  | .ite c a b => .ite c (earlier a) (earlier b)
  | .label l ss => .label l (earlier ss)
  | .seq ss => .seq (earlier ss)
  | s => s
def earlier : Ss → Ss
  | .cons (.set i (.call f a)) (.cons (.eval g) ss) => if f = lean_array_get_size then .cons (.eval g) (.cons (.set i (.call f a)) (earlier ss)) else .cons (.set i (.call f a)) (.cons (.eval g) (earlier ss))
  | .cons s ss => .cons (early s) (earlier ss)
  | .nil => .nil
end
def before : Fn := ⟨lenList.code.params, earlier lenList.code.body⟩
-- the capacity is 4 for 3 items
def roomy : Mem := put (memory 1 1 1 1 3) 8 16 (some (.int 4))
#guard ask functions roomy == some 3
#guard ask (altered lean_array_size further) roomy == some 4
#guard ask (altered lean_inc nothing) roomy == none
#guard ask (altered lenList before) roomy == none
-- where the array has another holder, the same fault is not seen: the theorem speaks of all counts
#guard ask (altered lenList before) (memory 1 1 1 2 3) == some 3
/-- What `len_right` says of C code, for one memory. -/
def Right (fs : Nat → Option Fn) : Prop := ∀ (m : Mem) (n : BitVec 64), C.Shape m 2 4 6 8 n → n.toNat < 2 ^ 63 → ask fs m = some (n.toNat : Int)
theorem roomy_shape : C.Shape roomy 2 4 6 8 3 := ⟨⟨1, rfl⟩, ⟨1, rfl⟩, rfl, rfl, ⟨1, rfl⟩, ⟨0, rfl, by decide⟩, rfl, ⟨1, rfl⟩, rfl, by decide, ⟨10, 12, by decide, ⟨by decide, by decide, by funext k; simp [roomy, put, memory]⟩, by decide, by decide, by funext k; simp [roomy, put, memory]⟩, by decide⟩
theorem further_refuted : ¬Right (altered lean_array_size further) := fun h => absurd (h roomy 3 roomy_shape (by decide)) (by decide)
theorem nothing_refuted : ¬Right (altered lean_inc nothing) := fun h => absurd (h (memory 1 1 1 1 3) 3 (memory_shape ..) (by decide)) (by decide)
theorem before_refuted : ¬Right (altered lenList before) := fun h => absurd (h (memory 1 1 1 1 3) 3 (memory_shape ..) (by decide)) (by decide)

-- the operators where a sign matters, and an overflow of signed integers, of which C says nothing
#guard Op.on .shr (.int 32 true) (.int (-1)) (.int 1) == some (.int (-1))
#guard Op.on .shr (.int 32 true) (.int (-5)) (.int 1) == some (.int (-3))
#guard Op.on .shr (.int 64 false) (.int (-1)) (.int 1) == some (.int 0x7fffffffffffffff)
#guard Op.on .add (.int 32 true) (.int 2147483647) (.int 1) == none
#guard Op.on .sub (.int 32 true) (.int (-2147483648)) (.int 1) == none
#guard Op.on .add (.int 32 false) (.int 4294967295) (.int 1) == some (.int 0)

/-- info: 'LeanPython.VM.Kernel.Model.native_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms native_iff
/-- info: 'LeanPython.VM.Kernel.C.len_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms C.len_right
/-- info: 'LeanPython.VM.Kernel.count_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count_call
/-- info: 'LeanPython.VM.Kernel.Model.unread_ground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unread_ground
/-- info: 'LeanPython.VM.Kernel.Model.holds_not' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms holds_not
end LeanPythonTest.NativeLen
