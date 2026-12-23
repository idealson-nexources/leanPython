/- Opcodes of CPython 3.12: numbers, inline caches, stack effects. -/
set_option autoImplicit false

namespace LeanPython.VM.Bytecode

namespace Op
def CACHE : Nat := 0
def POP_TOP : Nat := 1
def PUSH_NULL : Nat := 2
def INTERPRETER_EXIT : Nat := 3
def END_FOR : Nat := 4
def END_SEND : Nat := 5
def NOP : Nat := 9
def UNARY_NEGATIVE : Nat := 11
def UNARY_NOT : Nat := 12
def UNARY_INVERT : Nat := 15
def RESERVED : Nat := 17
def BINARY_SUBSCR : Nat := 25
def BINARY_SLICE : Nat := 26
def STORE_SLICE : Nat := 27
def GET_LEN : Nat := 30
def MATCH_MAPPING : Nat := 31
def MATCH_SEQUENCE : Nat := 32
def MATCH_KEYS : Nat := 33
def PUSH_EXC_INFO : Nat := 35
def CHECK_EXC_MATCH : Nat := 36
def CHECK_EG_MATCH : Nat := 37
def WITH_EXCEPT_START : Nat := 49
def GET_AITER : Nat := 50
def GET_ANEXT : Nat := 51
def BEFORE_ASYNC_WITH : Nat := 52
def BEFORE_WITH : Nat := 53
def END_ASYNC_FOR : Nat := 54
def CLEANUP_THROW : Nat := 55
def STORE_SUBSCR : Nat := 60
def DELETE_SUBSCR : Nat := 61
def GET_ITER : Nat := 68
def GET_YIELD_FROM_ITER : Nat := 69
def LOAD_BUILD_CLASS : Nat := 71
def LOAD_ASSERTION_ERROR : Nat := 74
def RETURN_GENERATOR : Nat := 75
def RETURN_VALUE : Nat := 83
def SETUP_ANNOTATIONS : Nat := 85
def LOAD_LOCALS : Nat := 87
def POP_EXCEPT : Nat := 89
def STORE_NAME : Nat := 90
def DELETE_NAME : Nat := 91
def UNPACK_SEQUENCE : Nat := 92
def FOR_ITER : Nat := 93
def UNPACK_EX : Nat := 94
def STORE_ATTR : Nat := 95
def DELETE_ATTR : Nat := 96
def STORE_GLOBAL : Nat := 97
def DELETE_GLOBAL : Nat := 98
def SWAP : Nat := 99
def LOAD_CONST : Nat := 100
def LOAD_NAME : Nat := 101
def BUILD_TUPLE : Nat := 102
def BUILD_LIST : Nat := 103
def BUILD_SET : Nat := 104
def BUILD_MAP : Nat := 105
def LOAD_ATTR : Nat := 106
def COMPARE_OP : Nat := 107
def IMPORT_NAME : Nat := 108
def IMPORT_FROM : Nat := 109
def JUMP_FORWARD : Nat := 110
def POP_JUMP_IF_FALSE : Nat := 114
def POP_JUMP_IF_TRUE : Nat := 115
def LOAD_GLOBAL : Nat := 116
def IS_OP : Nat := 117
def CONTAINS_OP : Nat := 118
def RERAISE : Nat := 119
def COPY : Nat := 120
def RETURN_CONST : Nat := 121
def BINARY_OP : Nat := 122
def SEND : Nat := 123
def LOAD_FAST : Nat := 124
def STORE_FAST : Nat := 125
def DELETE_FAST : Nat := 126
def LOAD_FAST_CHECK : Nat := 127
def POP_JUMP_IF_NOT_NONE : Nat := 128
def POP_JUMP_IF_NONE : Nat := 129
def RAISE_VARARGS : Nat := 130
def GET_AWAITABLE : Nat := 131
def MAKE_FUNCTION : Nat := 132
def BUILD_SLICE : Nat := 133
def JUMP_BACKWARD_NO_INTERRUPT : Nat := 134
def MAKE_CELL : Nat := 135
def LOAD_CLOSURE : Nat := 136
def LOAD_DEREF : Nat := 137
def STORE_DEREF : Nat := 138
def DELETE_DEREF : Nat := 139
def JUMP_BACKWARD : Nat := 140
def LOAD_SUPER_ATTR : Nat := 141
def CALL_FUNCTION_EX : Nat := 142
def LOAD_FAST_AND_CLEAR : Nat := 143
def EXTENDED_ARG : Nat := 144
def LIST_APPEND : Nat := 145
def SET_ADD : Nat := 146
def MAP_ADD : Nat := 147
def COPY_FREE_VARS : Nat := 149
def YIELD_VALUE : Nat := 150
def RESUME : Nat := 151
def MATCH_CLASS : Nat := 152
def FORMAT_VALUE : Nat := 155
def BUILD_CONST_KEY_MAP : Nat := 156
def BUILD_STRING : Nat := 157
def LIST_EXTEND : Nat := 162
def SET_UPDATE : Nat := 163
def DICT_MERGE : Nat := 164
def DICT_UPDATE : Nat := 165
def CALL : Nat := 171
def KW_NAMES : Nat := 172
def CALL_INTRINSIC_1 : Nat := 173
def CALL_INTRINSIC_2 : Nat := 174
def LOAD_FROM_DICT_OR_GLOBALS : Nat := 175
def LOAD_FROM_DICT_OR_DEREF : Nat := 176
def SETUP_FINALLY : Nat := 256
def SETUP_CLEANUP : Nat := 257
def SETUP_WITH : Nat := 258
def POP_BLOCK : Nat := 259
def JUMP : Nat := 260
def JUMP_NO_INTERRUPT : Nat := 261
def LOAD_METHOD : Nat := 262
def LOAD_SUPER_METHOD : Nat := 263
def LOAD_ZERO_SUPER_METHOD : Nat := 264
def LOAD_ZERO_SUPER_ATTR : Nat := 265
def STORE_FAST_MAYBE_NULL : Nat := 266
end Op
open Op

/-- Number of cache entries after an instruction. -/
def caches (op : Nat) : Nat :=
  if op == LOAD_ATTR then 9
  else if op == LOAD_GLOBAL || op == STORE_ATTR then 4
  else if op == CALL then 3
  else if op == BINARY_SUBSCR || op == STORE_SUBSCR || op == UNPACK_SEQUENCE || op == FOR_ITER || op == COMPARE_OP || op == BINARY_OP ||
    op == SEND || op == LOAD_SUPER_ATTR then 1
  else 0

/-- Code units taken by an instruction. -/
def instrSize (op arg : Nat) : Nat :=
  (if arg > 0xFFFFFF then 1 else 0) + (if arg > 0xFFFF then 1 else 0) + (if arg > 0xFF then 1 else 0) + 1 + caches op

def isJump (op : Nat) : Bool :=
  op == POP_JUMP_IF_FALSE || op == POP_JUMP_IF_TRUE || op == JUMP || op == JUMP_NO_INTERRUPT || op == FOR_ITER || op == SEND ||
  op == JUMP_FORWARD || op == JUMP_BACKWARD || op == JUMP_BACKWARD_NO_INTERRUPT || op == POP_JUMP_IF_NONE || op == POP_JUMP_IF_NOT_NONE
def isBlockPush (op : Nat) : Bool := op == SETUP_FINALLY || op == SETUP_WITH || op == SETUP_CLEANUP
def hasTarget (op : Nat) : Bool := isJump op || isBlockPush op
def isScopeExit (op : Nat) : Bool := op == RETURN_VALUE || op == RETURN_CONST || op == RAISE_VARARGS || op == RERAISE
def isTerminator (op : Nat) : Bool := isJump op || isScopeExit op
def isUncondJump (op : Nat) : Bool :=
  op == JUMP || op == JUMP_NO_INTERRUPT || op == JUMP_FORWARD || op == JUMP_BACKWARD || op == JUMP_BACKWARD_NO_INTERRUPT
def hasConst (op : Nat) : Bool := op == LOAD_CONST || op == RETURN_CONST || op == KW_NAMES
def hasArg (op : Nat) : Bool :=
  if op < 256 then op ≥ 90 else !(op == POP_BLOCK || isBlockPush op)

/-- Values popped and pushed by a real instruction. -/
def popPush (op : Nat) (a : Nat) : Option (Int × Int) :=
  let bit (k : Nat) : Int := if a &&& k != 0 then 1 else 0
  let n : Int := a
  match op with
  | 0 => some (0, 0) -- CACHE
  | 1 => some (1, 0) -- POP_TOP
  | 2 => some (0, 1) -- PUSH_NULL
  | 3 => some (1, 0) -- INTERPRETER_EXIT
  | 4 => some (2, 0) -- END_FOR
  | 5 => some (2, 1) -- END_SEND
  | 9 => some (0, 0) -- NOP
  | 11 => some (1, 1) -- UNARY_NEGATIVE
  | 12 => some (1, 1) -- UNARY_NOT
  | 15 => some (1, 1) -- UNARY_INVERT
  | 17 => some (0, 0) -- RESERVED
  | 25 => some (2, 1) -- BINARY_SUBSCR
  | 26 => some (3, 1) -- BINARY_SLICE
  | 27 => some (4, 0) -- STORE_SLICE
  | 30 => some (1, 2) -- GET_LEN
  | 31 => some (1, 2) -- MATCH_MAPPING
  | 32 => some (1, 2) -- MATCH_SEQUENCE
  | 33 => some (2, 3) -- MATCH_KEYS
  | 35 => some (1, 2) -- PUSH_EXC_INFO
  | 36 => some (2, 2) -- CHECK_EXC_MATCH
  | 37 => some (2, 2) -- CHECK_EG_MATCH
  | 49 => some (4, 5) -- WITH_EXCEPT_START
  | 50 => some (1, 1) -- GET_AITER
  | 51 => some (1, 2) -- GET_ANEXT
  | 52 => some (1, 2) -- BEFORE_ASYNC_WITH
  | 53 => some (1, 2) -- BEFORE_WITH
  | 54 => some (2, 0) -- END_ASYNC_FOR
  | 55 => some (3, 2) -- CLEANUP_THROW
  | 60 => some (3, 0) -- STORE_SUBSCR
  | 61 => some (2, 0) -- DELETE_SUBSCR
  | 68 => some (1, 1) -- GET_ITER
  | 69 => some (1, 1) -- GET_YIELD_FROM_ITER
  | 71 => some (0, 1) -- LOAD_BUILD_CLASS
  | 74 => some (0, 1) -- LOAD_ASSERTION_ERROR
  | 75 => some (0, 0) -- RETURN_GENERATOR
  | 83 => some (1, 0) -- RETURN_VALUE
  | 85 => some (0, 0) -- SETUP_ANNOTATIONS
  | 87 => some (0, 1) -- LOAD_LOCALS
  | 89 => some (1, 0) -- POP_EXCEPT
  | 90 => some (1, 0) -- STORE_NAME
  | 91 => some (0, 0) -- DELETE_NAME
  | 92 => some (1, n) -- UNPACK_SEQUENCE
  | 93 => some (1, 2) -- FOR_ITER
  | 94 => some (1, ((a &&& 255 : Nat)) + ((a >>> 8 : Nat)) + 1) -- UNPACK_EX
  | 95 => some (2, 0) -- STORE_ATTR
  | 96 => some (1, 0) -- DELETE_ATTR
  | 97 => some (1, 0) -- STORE_GLOBAL
  | 98 => some (0, 0) -- DELETE_GLOBAL
  | 99 => some ((n-2) + 2, (n-2) + 2) -- SWAP
  | 100 => some (0, 1) -- LOAD_CONST
  | 101 => some (0, 1) -- LOAD_NAME
  | 102 => some (n, 1) -- BUILD_TUPLE
  | 103 => some (n, 1) -- BUILD_LIST
  | 104 => some (n, 1) -- BUILD_SET
  | 105 => some (n*2, 1) -- BUILD_MAP
  | 106 => some (1, bit 1 + 1) -- LOAD_ATTR
  | 107 => some (2, 1) -- COMPARE_OP
  | 108 => some (2, 1) -- IMPORT_NAME
  | 109 => some (1, 2) -- IMPORT_FROM
  | 110 => some (0, 0) -- JUMP_FORWARD
  | 114 => some (1, 0) -- POP_JUMP_IF_FALSE
  | 115 => some (1, 0) -- POP_JUMP_IF_TRUE
  | 116 => some (0, bit 1 + 1) -- LOAD_GLOBAL
  | 117 => some (2, 1) -- IS_OP
  | 118 => some (2, 1) -- CONTAINS_OP
  | 119 => some (n + 1, n) -- RERAISE
  | 120 => some ((n-1) + 1, (n-1) + 2) -- COPY
  | 121 => some (0, 0) -- RETURN_CONST
  | 122 => some (2, 1) -- BINARY_OP
  | 123 => some (2, 2) -- SEND
  | 124 => some (0, 1) -- LOAD_FAST
  | 125 => some (1, 0) -- STORE_FAST
  | 126 => some (0, 0) -- DELETE_FAST
  | 127 => some (0, 1) -- LOAD_FAST_CHECK
  | 128 => some (1, 0) -- POP_JUMP_IF_NOT_NONE
  | 129 => some (1, 0) -- POP_JUMP_IF_NONE
  | 130 => some (n, 0) -- RAISE_VARARGS
  | 131 => some (1, 1) -- GET_AWAITABLE
  | 132 => some (bit 1 + bit 2 + bit 4 + bit 8 + 1, 1) -- MAKE_FUNCTION
  | 133 => some ((if a == 3 then 1 else 0) + 2, 1) -- BUILD_SLICE
  | 134 => some (0, 0) -- JUMP_BACKWARD_NO_INTERRUPT
  | 135 => some (0, 0) -- MAKE_CELL
  | 136 => some (0, 1) -- LOAD_CLOSURE
  | 137 => some (0, 1) -- LOAD_DEREF
  | 138 => some (1, 0) -- STORE_DEREF
  | 139 => some (0, 0) -- DELETE_DEREF
  | 140 => some (0, 0) -- JUMP_BACKWARD
  | 141 => some (3, bit 1 + 1) -- LOAD_SUPER_ATTR
  | 142 => some (bit 1 + 3, 1) -- CALL_FUNCTION_EX
  | 143 => some (0, 1) -- LOAD_FAST_AND_CLEAR
  | 144 => some (0, 0) -- EXTENDED_ARG
  | 145 => some ((n-1) + 2, (n-1) + 1) -- LIST_APPEND
  | 146 => some ((n-1) + 2, (n-1) + 1) -- SET_ADD
  | 147 => some (2, 0) -- MAP_ADD
  | 149 => some (0, 0) -- COPY_FREE_VARS
  | 150 => some (1, 1) -- YIELD_VALUE
  | 151 => some (0, 0) -- RESUME
  | 152 => some (3, 1) -- MATCH_CLASS
  | 155 => some (bit 4 + 1, 1) -- FORMAT_VALUE
  | 156 => some (n + 1, 1) -- BUILD_CONST_KEY_MAP
  | 157 => some (n, 1) -- BUILD_STRING
  | 162 => some ((n-1) + 2, (n-1) + 1) -- LIST_EXTEND
  | 163 => some ((n-1) + 2, (n-1) + 1) -- SET_UPDATE
  | 164 => some (1, 0) -- DICT_MERGE
  | 165 => some (1, 0) -- DICT_UPDATE
  | 171 => some (n + 2, 1) -- CALL
  | 172 => some (0, 0) -- KW_NAMES
  | 173 => some (1, 1) -- CALL_INTRINSIC_1
  | 174 => some (2, 1) -- CALL_INTRINSIC_2
  | 175 => some (1, 1) -- LOAD_FROM_DICT_OR_GLOBALS
  | 176 => some (1, 1) -- LOAD_FROM_DICT_OR_DEREF
  | _ => none

/-- Change of the stack depth; `jump`: 0 without jumping, 1 when jumping, -1 the larger one. -/
def stackEffect (op arg : Nat) (jump : Int) : Option Int :=
  if op < 256 then (popPush op arg).map fun (a, b) => b - a
  else if op == POP_BLOCK || op == JUMP || op == JUMP_NO_INTERRUPT then some 0
  else if op == SETUP_FINALLY || op == SETUP_WITH then some (if jump != 0 then 1 else 0)
  else if op == SETUP_CLEANUP then some (if jump != 0 then 2 else 0)
  else if op == LOAD_METHOD then some 1
  else if op == STORE_FAST_MAYBE_NULL || op == LOAD_SUPER_METHOD || op == LOAD_ZERO_SUPER_METHOD || op == LOAD_ZERO_SUPER_ATTR then some (-1)
  else none

/-- A source range; lines are -1 when unknown. -/
structure Loc where
  l : Int := -1
  el : Int := -1
  c : Int := -1
  ec : Int := -1
  deriving Inhabited, BEq, Repr
def noLoc : Loc := {}

structure Instr where
  op : Nat
  arg : Nat := 0
  loc : Loc := {}
  /-- Exception handler: offset, stack depth, whether the instruction's index is kept. -/
  handler : Option (Nat × Int × Bool) := none
  deriving Inhabited

/-- Constants of a code object. Floats are kept as bits, so that `-0.0` differs from `0.0`. -/
inductive K where
  | none_ | ellipsis
  | bool (b : Bool)
  | int (n : Int)
  | float (x : UInt64)
  | complex (re im : UInt64)
  | str (s : String)
  | bytes (b : ByteArray)
  | tuple (xs : List K)
  | fset (xs : List K)
  /-- A nested code object, by the number of its scope. -/
  | code (scope : Nat)
  deriving Inhabited

partial def K.beq : K → K → Bool
  | .none_, .none_ | .ellipsis, .ellipsis => true
  | .bool a, .bool b => a == b
  | .int a, .int b => a == b
  | .float a, .float b => a == b
  | .complex a b, .complex c d => a == c && b == d
  | .str a, .str b => a == b
  | .bytes a, .bytes b => a == b
  | .tuple a, .tuple b => a.length == b.length && (a.zip b).all fun (x, y) => x.beq y
  | .fset a, .fset b => a.length == b.length && a.all fun x => b.any x.beq
  | .code a, .code b => a == b
  | _, _ => false
instance : BEq K := ⟨K.beq⟩
partial def K.hash : K → UInt64
  | .none_ => 1
  | .ellipsis => 2
  | .bool b => if b then 3 else 4
  | .int n => mixHash 5 (Hashable.hash n)
  | .float x => mixHash 6 x
  | .complex a b => mixHash (mixHash 7 a) b
  | .str s => mixHash 8 (Hashable.hash s)
  | .bytes b => mixHash 9 (Hashable.hash b)
  | .tuple xs => xs.foldl (fun h x => mixHash h x.hash) 10
  | .fset xs => xs.foldl (fun h x => h + x.hash) 11
  | .code n => mixHash 12 (Hashable.hash n)
instance : Hashable K := ⟨K.hash⟩

end LeanPython.VM.Bytecode
