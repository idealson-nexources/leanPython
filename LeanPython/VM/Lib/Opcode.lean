/- `_opcode`: how much each bytecode instruction of CPython 3.12 changes the height of the stack. -/
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM.Opcode

/-- With an argument or not, effect for the argument 0, change for each unit of the argument, ranges of instructions. -/
def effects : List (Bool × Int × Int × List (Nat × Nat)) := [
  (false, -4, 0, [(27, 27)]),
  (false, -3, 0, [(60, 60)]),
  (false, -2, 0, [(4, 4), (26, 26), (54, 54), (61, 61)]),
  (false, -1, 0, [(1, 1), (3, 3), (5, 5), (25, 25), (55, 55), (83, 83), (89, 89)]),
  (false, 0, 0, [(0, 0), (9, 9), (11, 12), (15, 15), (17, 17), (36, 37), (50, 50), (68, 69), (75, 75), (85, 85), (259, 259)]),
  (false, 1, 0, [(2, 2), (30, 33), (35, 35), (49, 49), (51, 53), (71, 71), (74, 74), (87, 87)]),
  (true, -2, 0, [(95, 95), (147, 147), (152, 152), (251, 251)]),
  (true, -1, -1, [(171, 171)]),
  (true, -1, 0, [(90, 90), (96, 97), (107, 108), (114, 115), (117, 119), (122, 122), (125, 125), (128, 129), (138, 138), (145, 146), (162, 165), (174,
    174), (242, 242), (252, 252), (263, 266)]),
  (true, -1, 1, [(92, 92)]),
  (true, 0, -1, [(130, 130), (156, 156)]),
  (true, 0, 0, [(91, 91), (98, 99), (110, 110), (121, 121), (123, 123), (126, 126), (131, 131), (134, 135), (139, 140), (144, 144), (149, 151), (172,
    173), (175, 176), (238, 241), (243, 250), (253, 253), (260, 261)]),
  (true, 0, 1, [(94, 94)]),
  (true, 1, -2, [(105, 105)]),
  (true, 1, -1, [(102, 104), (157, 157)]),
  (true, 1, 0, [(93, 93), (100, 101), (109, 109), (120, 120), (124, 124), (127, 127), (136, 137), (143, 143), (262, 262)])]

def effect (op : Nat) (arg : Int) (jump : Option Bool) : Option Int :=
  let bit (n : Nat) : Int := ((arg % 4294967296).toNat >>> n) % 2
  match op with
  | 106 => some (bit 0)
  | 116 => some (1 + bit 0)
  | 132 => some (-(bit 0 + bit 1 + bit 2 + bit 3))
  | 133 => some (if arg == 3 then -2 else -1)
  | 141 | 237 => some (-2 + bit 0)
  | 142 => some (-2 - bit 0)
  | 155 => some (-(bit 2))
  | 256 | 258 => some (if jump == some false then 0 else 1)
  | 257 => some (if jump == some false then 0 else 2)
  | _ => (effects.find? fun (_, _, _, l) => l.any fun (a, b) => a ≤ op && op ≤ b).map fun (_, c, d, _) => c + d * arg
def hasArg (op : Int) : Bool :=
  op ≥ 90 && (op < 254 || (effects.any fun (h, _, _, l) => h && l.any fun (a, b) => a ≤ op && op ≤ b))

initialize do
  defMod "_opcode" do return [
    ← fnS "_opcode" "stack_effect" "opcode, oparg=None, /, *, jump=None" fun a => do
      let op ← cInt a[0]!
      let absent (v : Value) : Bool := v matches .unbound || v matches .none
      let arg ← if hasArg op then do
          if absent a[1]! then valueError "stack_effect: opcode requires oparg but oparg was not specified"
          cInt a[1]!
        else do
          if !absent a[1]! then valueError "stack_effect: opcode does not permit oparg but oparg was specified"
          pure 0
      let jump ← match a[2]! with
        | .unbound | .none => pure none
        | .bool b => pure (some b)
        | _ => valueError "stack_effect: jump must be False, True or None"
      match if op < 0 then none else effect op.toNat arg jump with
      | some n => return .int n
      | none => valueError "invalid opcode or oparg",
    ← fnS "_opcode" "get_specialization_stats" "" fun _ => return .none]

end LeanPython.VM.Opcode
