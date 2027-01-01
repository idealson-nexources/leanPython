/- Resolved intermediate representation executed by the interpreter.
Names are resolved to frame slots at compile time. A slot holds either a value or, when
an inner function captures it, a cell shared with that function. -/
import LeanPython.VM.Value
import LeanPython.VM.Fast
import LeanPython.AST.Types
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

inductive CodeKind where | plain | gen | coro | agen
  deriving BEq, Inhabited

/-- A long text that is seldom read, and may be packed. -/
inductive Packed where | plain (s : String) | packed (b : ByteArray)
  deriving Inhabited
/-- Bytes of such texts met since the start. -/
initialize packedSeen : Cell USize ← mkCell 0
/-- A shorter text is never packed. -/
def packedFrom : USize := 2048
/-- The first 4 MB stay as they are: a small program has nothing to win, and pays nothing. -/
def Packed.of (s : String) : BaseIO Packed := do
  let n := s.utf8ByteSize.toUSize
  if n < packedFrom then return .plain s
  let t ← packedSeen.get
  packedSeen.set (t + n)
  if t < 0x400000 then return .plain s
  let b := packText s
  return if b.size == 0 then .plain s else .packed b
def Packed.text : Packed → String
  | .plain s => s
  | .packed b => unpackText b
/-- The packed form, for a file that keeps it: empty if the text is not worth it. -/
def Packed.bytes : Packed → ByteArray
  | .plain s => if s.utf8ByteSize.toUSize < packedFrom then .empty else packText s
  | .packed b => b
/-- Is this the same text? A text is packed in one way only. -/
def Packed.same : Packed → Packed → Bool
  | .packed a, .packed b => samePacked a b
  | a, b => a.text == b.text

/-- What a code object was compiled from; enough to compile it again. -/
structure Origin where
  /-- The source, read by `Origin.src`: for the bytecode, `marshal`, comparisons of code. -/
  source : Packed := .plain ""
  /-- 0 exec, 1 eval, 2 single -/
  mode : Nat := 0
  optimize : Nat := 0
  topAwait : Bool := false
  annotations : Bool := false
  barry : Bool := false
  /-- As in `Symtab.Future`. -/
  old : Nat := 0
  /-- For what was compiled from a syntax tree: that tree in a form that `marshal` writes. -/
  tree : Option (BaseIO Value) := none
  deriving Inhabited
/-- Unpacked at each call. -/
def Origin.src (o : Origin) : String := o.source.text

/-- First character of the internal names of slots, which no name has: `$` can be in those of a tree that a program made (pytest does). -/
def slotMark : String := "\x00"
/-- Name of the variable in a slot: `slotMark` and `x` hold the variable `x` of a comprehension, other names with the mark are temporary. -/
def shownSlot (n : String) : Option String :=
  -- this is asked for each variable whenever a frame is looked at
  if n.isEmpty || String.Pos.Raw.get n ⟨0⟩ != '\x00' then some n else
  if n.utf8ByteSize == 1 then none else
  let c := String.Pos.Raw.get n ⟨1⟩
  if c == '!' || c.isDigit then none else some (n.drop 1).toString

/-- What CPython 3.12 would hold of the code besides its description. -/
structure Raw where
  code : ByteArray := .empty
  lines : ByteArray := .empty
  excs : ByteArray := .empty
  consts : Array Value := #[]
  names : Array String := #[]
  stack : Nat := 0
  /-- Variables of the frame and their kinds: 32 local, 64 cell, 128 free, 16 hidden. -/
  locals : Array (String × Nat) := #[]
  deriving Inhabited

/-- Everything about a function except its body. Slots start with the positional
parameters, then keyword-only ones, `*args`, `**kwargs`. The collector knows the places of `consts`, `origin`
and `raw` (`Gc.kids`): the other members may not lead to a Python object. -/
structure CodeInfo where
  name : String
  qual : String
  file : String
  line : Nat := 0
  params : Array String := #[]
  nposonly : Nat := 0
  npos : Nat := 0
  nkw : Nat := 0
  hasVar : Bool := false
  hasKw : Bool := false
  /-- Only positional parameters, no captured variable: a call fills the first slots. Set by `mkCode`. -/
  simple : Bool := false
  names : Array String := #[]
  consts : Array Value := #[]
  slotNames : Array String := #[]
  /-- Slots captured by inner functions. -/
  cells : Array Nat := #[]
  /-- Captured variables: slot in the enclosing frame, slot here. -/
  caps : Array (Nat × Nat) := #[]
  kind : CodeKind := .plain
  doc : Option String := none
  /-- Runs with the namespace of the frame that created it (type parameters in a class). -/
  useNs : Bool := false
  /-- `co_flags` -/
  flags : Nat := 0
  /-- First slot is `__class__` (class bodies). -/
  hasClass : Bool := false
  endLine : Nat := 0
  origin : Option Origin := none
  /-- Number of the code object within its origin. -/
  no : Nat := 0
  /-- Number of its symbol table. -/
  ste : Nat := 0
  /-- The order of `slotNames` may differ from that of `co_varnames` (comprehensions in the same frame, `finally`…). -/
  inlines : Bool := false
  /-- Given instead of worked out from the source (`replace`, `types.CodeType`). -/
  raw : Option Raw := none
  /-- What runs is that bytecode, not a tree. -/
  coded : Bool := false
  /-- Names a function that begins to trace or monitor: runs bytecode from its start, as a frame does not change on the way. Set by `mkCode`. -/
  tracer : Bool := false
  /-- Made by `code.replace`: it is the program's own, whatever its file says. -/
  remade : Bool := false
  deriving Inhabited

/-- Operations without a syntax of their own. -/
inductive Intr where
  /-- name, bound function or `None`, whether the bound lists constraints -/
  | typeVar
  | paramSpec
  | typeVarTuple
  /-- name, type parameters or `None`, function computing the value -/
  | typeAlias
  /-- function, type parameters -/
  | setParams
  | genericBase
  | iter
  | aiter
  /-- Awaitable of the next item. -/
  | anext
  /-- `(__aexit__, awaitable of __aenter__())` -/
  | aenter
  /-- Check that the result of `__aexit__` can be awaited. -/
  | aexit
  /-- `(type, value, traceback)` of the handled exception. -/
  | excInfo
  /-- Print the result of an interactive statement. -/
  | display
  deriving Inhabited, BEq

mutual
inductive E where
  | const (v : Value)
  | loc (i : Nat) (name : String) (p : Nat)
  /-- Read a temporary and empty it. -/
  | take (i : Nat)
  /-- Globals, then builtins. -/
  | glob (n : Nm) (p : Nat)
  /-- Namespace dict, then the captured slot, then globals and builtins. -/
  | name (n : Nm) (slot : Option Nat) (p : Nat)
  | tuple (es : Array E)
  | list (es : Array E)
  | set (p : Nat) (es : Array E)
  | dict (p : Nat) (ps : Array (Option E × E))
  | bin (p : Nat) (op : BinOp) (a b : E)
  | un (p : Nat) (op : UnaryOp) (a : E)
  | and_ (p : Nat) (a b : E)
  | or_ (p : Nat) (a b : E)
  | cmp (p : Nat) (a : E) (rest : Array (CmpOp × E))
  /-- `p` packs the source range (see `packPos`). -/
  | call (p : Nat) (f : E) (args : Array E)
  | callX (p : Nat) (f : E) (args : Array E) (kw : Array (Option String × E))
  /-- `o.n(args)`; `at_` is the range of `o.n`, for the errors in reading it. -/
  | meth (p at_ : Nat) (o : E) (n : Nm) (args : Array E)
  | attr (p : Nat) (o : E) (n : Nm)
  | sub (p : Nat) (o i : E)
  | slice (a b c : E)
  | ite (c a b : E)
  | star (p : Nat) (e : E)
  /-- Kind 0 list, 1 set, 2 dict. `fresh` slots are set aside while it runs. -/
  | comp (p : Nat) (kind : Nat) (fresh : Array Nat) (gens : Array G) (elt val : E)
  | fstr (ps : Array E)
  | fmt (p : Nat) (e : E) (conv : Option Char) (spec : Option E)
  | walrus (t : T) (e : E)
  /-- `e`, which begins on another line than what comes before it; `back`: then tell of this line again. -/
  | line (p back : Nat) (e : E)
  /-- `super()`: slots of `__class__` and of the first parameter. -/
  | super0 (p : Nat) (cls self : Option Nat)
  /-- `ann` evaluates to the annotations. -/
  | fn (code : Code) (defaults : Array E) (kwDefaults : Array (Option E)) (ann : Option E)
  | cls (code : Code) (p : Nat) (bases : Array E) (kw : Array (Option String × E))
  /-- Annotations of a function; `star` for that of `*args: *Ts`. -/
  | annDict (items : Array (String × E))
  /-- Internal operation (see `Intr`). -/
  | intr (p : Nat) (op : Intr) (args : Array E)
/-- `for t in it if …` -/
inductive G where
  | mk (p : Nat) (t : T) (it : E) (ifs : Array E)
/-- Assignment target. -/
inductive T where
  | loc (i : Nat)
  | glob (n : Nm)
  | name (n : Nm)
  | attr (p : Nat) (o : E) (n : Nm)
  | sub (p : Nat) (o i : E)
  | seq (p : Nat) (ts : Array T) (star : Option Nat)
  | drop
  /-- A target of a statement over several lines, told to trace functions. -/
  | at_ (p : Nat) (t : T)
inductive P where
  | val (p : Nat) (e : E)
  | cls (p : Nat) (c : E) (pos : Array P) (names : Array String) (pats : Array P)
  | wild
  | cap (t : T) (p : Option P)
  | or (ps : Array P)
  | seq (p : Nat) (ps : Array P)
  | star (t : Option T)
  | map (p : Nat) (keys : Array E) (pats : Array P) (rest : Option T)
inductive S where
  | expr (e : E)
  | assign (ts : Array T) (e : E)
  /-- `back` is `lastOf` the position of `t`, of an attribute or an item: where the result is put away. -/
  | aug (t : T) (op : BinOp) (e : E) (back : Nat)
  | ret (e : E)
  | ite (c : E) (a b : Block)
  | loop (c : E) (body orelse : Block)
  /-- `p` is the position of the iterable; `it` wrapped in `star` is already an iterator. -/
  | for_ (p : Nat) (t : T) (it : E) (body orelse : Block)
  | with_ (p : Nat) (ctx : E) (t : Option T) (body : Block)
  | try_ (body : Block) (hs : Array H) (orelse fin : Block) (star : Bool)
  | raise (e cause : Option E)
  | assert (e : E) (msg : Option E)
  | del (ts : Array T)
  /-- Module name; bind the full module (`as`) or its root package. -/
  | import_ (n : String) (full : Bool) (t : T)
  | importFrom (m : String) (level : Nat) (names : Array (String × T))
  | importStar (m : String) (level : Nat)
  | match_ (e : E) (cases : Array C)
  | pass
  /-- Create `__annotations__` in the namespace. -/
  | setupAnn
  | brk
  | cont
  | yield_ (t : T) (e : E)
  | yieldFrom (t : T) (e : E) (await : Bool)
  /-- The whole body of a code object given as bytecode: the program for `Bytecode/Run.lean`. -/
  | run (p : U)
inductive H where
  | mk (p : Nat) (type : Option E) (name : Option T) (body : Block)
inductive C where
  /-- `pos`: where the pattern is. -/
  | mk (pos : Nat) (p : P) (guard : Option E) (body : Block)
/-- Statements with their packed source ranges; `susp` if a generator may suspend inside. -/
inductive Block where
  | mk (ss : Array S) (pos : Array Nat) (susp : Bool)
inductive Code where
  /-- `self` is the Python code object. The body is large and changes nothing for the garbage
  collector (`Gc.lean`), which does not look into thunks. -/
  | mk (info : CodeInfo) (body_ : Thunk Block) (self : Value)
end

instance : Inhabited E := ⟨.const .none⟩
instance : Inhabited S := ⟨.pass⟩
instance : Inhabited T := ⟨.loc 0⟩
instance : Inhabited P := ⟨.wild⟩
instance : Inhabited Block := ⟨.mk #[] #[] false⟩
instance : Inhabited Code := ⟨.mk default (.pure default) .none⟩
@[inline] def Code.info : Code → CodeInfo | .mk i _ _ => i
@[inline] def Code.body : Code → Block | .mk _ b _ => b.get
@[inline] def Code.body_ : Code → Thunk Block | .mk _ b _ => b
@[inline] def Code.self : Code → Value | .mk _ _ s => s
@[inline] def Block.susp : Block → Bool | .mk _ _ b => b
@[inline] def Block.size : Block → Nat | .mk ss _ _ => ss.size

-- ============================================================
-- Runtime structures built on code
-- ============================================================

/-- Source range as one number: line, end line, column, end column. -/
def packPos (l el c ec : Nat) : Nat := (((l * 1048576 + min (el - l) 524287) * 65536 + min c 65535) * 65536) + min ec 65535
@[inline] def posLine (p : Nat) : Nat := p >>> 52
/-- (line, end line, column, end column) -/
def unpackPos (p : Nat) : Nat × Nat × Nat × Nat :=
  let l := p >>> 52
  (l, l + (p >>> 32) % 524288, (p >>> 16) % 65536, p % 65536)
/-- The same range, for the last of its instructions that may run code of the program: `x[k] += 1` reads and stores at one place. -/
def lastOf (p : Nat) : Nat := p ||| 0x8000000000000
def isLast (p : Nat) : Bool := p.testBit 51
def S.backOf (t : T) : Nat := match t with | .attr q .. | .sub q .. => lastOf q | _ => 0

structure FuncData where
  code : Code
  defaults : Array Value
  /-- `Dict` or `none`. -/
  kwDefaults : Value := .none
  caps : Array Value
  /-- `Dict` -/
  globals : U
  /-- `Dict` of assigned attributes. -/
  attrs : U
  name : String := ""
  qual : String := ""
  /-- `unbound`: taken from the code. -/
  doc : Value := .unbound
  /-- `unbound`: taken from the globals. -/
  module : Value := .unbound
  /-- A dict; or the names and values, one after the other in a tuple, as `def` leaves them until somebody asks (`annotationsOf`). -/
  ann : Value := .none
  typeParams : Value := .none
  /-- `Dict` namespace for `useNs` code. -/
  ns : Option U := none
  /-- `Dict` of built-in names. -/
  builtins : U
  guard : Option Guard := none
  /-- `__defaults__` was set to an empty tuple. -/
  noDefaults : Bool := false
  /-- The C function that `PyFunction_SetVectorcall` gave, which runs in the place of the code, or 0. The code is not `simple` then (`FuncData.withCode`). -/
  vector : USize := 0
  /-- `func_version`; 0 while it is that of the code object. -/
  version : Nat := 0

/-- `__defaults__` -/
def FuncData.defaultsV (d : FuncData) : Value := if d.defaults.isEmpty && !d.noDefaults then .none else .tuple d.defaults

structure Frame where
  /-- Slots of the code, then the `Dict` of the frame object (created on demand) and the last position. -/
  locals : Cell (Array Value)
  globals : U
  /-- Namespace dict for class bodies and modules. -/
  ns : Option U
  code : Code
  /-- Calling frame, and the position it was executing. -/
  back : Option Frame := none
  callPos : Nat := 0
  /-- Namespace given by the caller or a metaclass's `__prepare__` when it is not a plain dict. -/
  nsObj : Value := .unbound
  /-- `Dict` used for names found nowhere else. -/
  builtins : U
  /-- Generator running in this frame. -/
  gen : Value := .none
instance : Nonempty Frame :=
  let u := Classical.choice (inferInstanceAs (Nonempty U))
  ⟨{ locals := Classical.choice inferInstance, globals := u, ns := none, code := default, builtins := u }⟩

/-- What is left of a frame that ended. -/
inductive Ended where
  | clean
  /-- What it held waits for its finalizer. -/
  | waits
  /-- The same, and here are the variables after that one. -/
  | more (fr : Frame)
instance : Nonempty Ended := ⟨.clean⟩
-- writes: the slots of frames are never anchored
@[extern c inline "({ extern void* lp_pool_[8]; extern lean_object* lp_let_go(lean_object*); lean_object* f_ = #1; lean_object* e_ = lean_box(0); if (lean_is_exclusive(f_)) { lean_object* r_ = lean_ctor_get(f_, 0); unsigned k_ = 0; \
  if (lean_is_exclusive(r_)) { lean_object* a_ = ((lean_ref_object*)r_)->m_value; if (a_ && lean_is_exclusive(a_)) { \
  size_t n_ = lean_array_size(a_); lean_object** p_ = lean_array_cptr(a_); size_t i_ = 0; for (; i_ < n_; i_++) { lean_object* x_ = p_[i_]; if (lean_is_scalar(x_)) continue; \
  if (lean_is_exclusive(x_)) { p_[i_] = lean_box(0); if (__builtin_expect(lp_pool_[6] != 0, 0) && (0xB203800u >> lean_ptr_tag(x_)) & 1) lp_let_go(x_); else lean_dec_ref_cold(x_); if (__builtin_expect(*(lean_object* volatile*)&((lean_ref_object*)#2)->m_value != lean_box(0), 0)) break; } else lean_dec_ref(x_); } \
  if (__builtin_expect(i_ < n_, 0)) { for (size_t j_ = 0; j_ < i_; j_++) p_[j_] = lean_box(0); e_ = lean_alloc_ctor(2, 1, 0); lean_ctor_set(e_, 0, f_); } \
  else { if (lean_array_capacity(a_) == 13) { if ((size_t)lp_pool_[5] < 64) { *(void**)a_ = lp_pool_[4]; lp_pool_[4] = a_; lp_pool_[5] = (void*)((size_t)lp_pool_[5] + 1); } else lean_free_object(a_); } else lean_free_object(a_); if ((size_t)lp_pool_[1] < 64) { *(void**)r_ = lp_pool_[0]; lp_pool_[0] = r_; lp_pool_[1] = (void*)((size_t)lp_pool_[1] + 1); } else lean_free_object(r_); k_ = 1; } } } \
  if (__builtin_expect(lean_is_scalar(e_), 1)) { for (; k_ < 9; k_++) lean_dec(lean_ctor_get(f_, k_)); if ((size_t)lp_pool_[3] < 64) { *(void**)f_ = lp_pool_[2]; lp_pool_[2] = f_; lp_pool_[3] = (void*)((size_t)lp_pool_[3] + 1); } else lean_free_object(f_); } } else lean_dec_ref(f_); \
  if (__builtin_expect(lean_is_scalar(e_) && *(lean_object* volatile*)&((lean_ref_object*)#2)->m_value != lean_box(0), 0)) e_ = lean_box(1); e_; })"]
private opaque dropFramePrim (fr : Frame) (attention : @& Late Bool) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Ended // Lists (· = fr.locals.ref) w o.state } := ⟨⟨.clean, w⟩, .refl _ w⟩
/-- Drop a frame that has returned: unless something keeps it, its variables are released from the first to the last, as CPython does (Lean
would begin with the last), up to one whose end has consequences. -/
@[inline] def dropFrame (fr : Frame) : BaseIO Ended := fun w => (dropFramePrim fr attention w).1
theorem dropFrame_lists (fr : Frame) (w : ST.Internal.Void IO.RealWorld) : Lists (· = fr.locals.ref) w (dropFrame fr w).state := (dropFramePrim fr attention w).2

/-- Is this a usual call: positional arguments only, as many as there are parameters, of a function that needs nothing special, while nobody watches what runs? Nothing
is counted. `CodeInfo`: the field 6 is `npos`, the bytes 2, 3, 4, 7, 8 are `simple`, `kind`, `useNs`, `coded`, `tracer`. -/
@[extern c inline "({ lean_object* i_ = lean_ctor_get(lean_ctor_get(((lean_ref_object*)#1)->m_value, 0), 0); uint8_t* b_ = (uint8_t*)(lean_ctor_obj_cptr(i_) + lean_ctor_num_objs(i_)); \
  (uint8_t)(b_[2] && !(b_[3] | b_[4] | b_[7] | b_[8]) && lean_ctor_get(i_, 6) == lean_box(lean_array_size(#2)) && lean_array_size(#3) == 0 && \
  !(lean_unbox(((lean_ref_object*)#4)->m_value) & 255) && !(lean_unbox(((lean_ref_object*)#5)->m_value) & 255)); })"]
private opaque usualPrim (r : @& U) (args : @& Array Value) (kw : @& Kw) (tracing watching : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // o.state = w } := ⟨⟨false, w⟩, rfl⟩
@[noinline] def usualCall (r : @& U) (args : @& Array Value) (kw : @& Kw) (tracing watching : @& U) : BaseIO Bool := fun w => (usualPrim r args kw tracing watching w).1
/-- It reads the content of three cells, none of them a `Late` (whose handle nobody has), nothing else: so what it says depends on the world, on the arguments and on nothing that the world does not have, and the world stays. -/
theorem usualCall_state (r : U) (args : Array Value) (kw : Kw) (a b : U) (w : ST.Internal.Void IO.RealWorld) : (usualCall r args kw a b w).state = w := (usualPrim r args kw a b w).2
example : CodeKind.plain.ctorIdx = 0 := rfl
/-- The same but for the arguments and the cells: a call of a function, no generator, that needs nothing special once its arguments are in their places. -/
@[extern c inline "({ lean_object* i_ = lean_ctor_get(lean_ctor_get(((lean_ref_object*)#1)->m_value, 0), 0); uint8_t* b_ = (uint8_t*)(lean_ctor_obj_cptr(i_) + lean_ctor_num_objs(i_)); \
  (uint8_t)(!(b_[3] | b_[4] | b_[7] | b_[8]) && !(lean_unbox(((lean_ref_object*)#2)->m_value) & 255) && !(lean_unbox(((lean_ref_object*)#3)->m_value) & 255)); })"]
private opaque plainPrim (r : @& U) (tracing watching : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // o.state = w } := ⟨⟨false, w⟩, rfl⟩
@[noinline] def plainCall (r : @& U) (tracing watching : @& U) : BaseIO Bool := fun w => (plainPrim r tracing watching w).1
theorem plainCall_state (r a b : U) (w : ST.Internal.Void IO.RealWorld) : (plainCall r a b w).state = w := (plainPrim r a b w).2

/-- The frame of a usual call of the function `r`, with room for its variables; `cur`: `curFrame`, `pos`: `curPos`. `FuncData`: the field 0 is the code, 4 the globals, 13 the
built-in names. The blocks are those of calls that have ended (`lp_pool_`). -/
-- writes: an array that nothing else has
@[extern c inline "({ extern void* lp_pool_[8]; lean_object* a_ = #2; lean_object* d_ = ((lean_ref_object*)#1)->m_value; lean_object* cd_ = lean_ctor_get(d_, 0); lean_object* gl_ = lean_ctor_get(d_, 4); lean_object* bi_ = lean_ctor_get(d_, 13); \
  lean_object* ba_ = ((lean_ref_object*)#3)->m_value; lean_object* at_ = ((lean_ref_object*)#4)->m_value; size_t s_ = lean_array_size(a_), n_ = lean_array_size(lean_ctor_get(lean_ctor_get(cd_, 0), 10)) + 2; \
  if (!lean_is_exclusive(a_) || lean_array_capacity(a_) < n_) { lean_object* t_ = lean_alloc_array(s_, n_); int x_ = lean_is_exclusive(a_); for (size_t k_ = 0; k_ < s_; k_++) { lean_object* e_ = lean_to_array(a_)->m_data[k_]; \
    if (!x_) lean_inc(e_); lean_to_array(t_)->m_data[k_] = e_; } if (x_) lean_to_array(a_)->m_size = 0; lean_dec(a_); a_ = t_; } \
  for (size_t k_ = s_; k_ < n_; k_++) lean_to_array(a_)->m_data[k_] = lean_box(0); lean_to_array(a_)->m_size = n_; \
  lean_object *r_, *f_; if (lp_pool_[0]) { r_ = (lean_object*)lp_pool_[0]; lp_pool_[0] = *(void**)r_; lp_pool_[1] = (void*)((size_t)lp_pool_[1] - 1); r_->m_cs_sz = 16; } else r_ = lean_alloc_small_object(16); lean_set_st_header(r_, LeanRef, 0); ((lean_ref_object*)r_)->m_value = a_; \
  if (lp_pool_[2]) { f_ = (lean_object*)lp_pool_[2]; lp_pool_[2] = *(void**)f_; lp_pool_[3] = (void*)((size_t)lp_pool_[3] - 1); f_->m_cs_sz = 80; } else f_ = lean_alloc_small_object(80); lean_set_st_header(f_, 0, 9); lean_inc(gl_); lean_inc(cd_); lean_inc(bi_); lean_inc(ba_); lean_inc(at_); lean_ctor_set(f_, 0, r_); lean_ctor_set(f_, 1, gl_); lean_ctor_set(f_, 2, lean_box(0)); \
  lean_ctor_set(f_, 3, cd_); lean_ctor_set(f_, 4, ba_); lean_ctor_set(f_, 5, at_); lean_ctor_set(f_, 6, lean_box(0)); lean_ctor_set(f_, 7, bi_); lean_ctor_set(f_, 8, lean_box(2)); f_; })"]
private opaque openPrim (r : @& U) (args : Array Value) (cur pos : @& U) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Frame // Lists (· = o.val.locals.ref) w o.state } := ⟨⟨Classical.ofNonempty, w⟩, .refl _ w⟩
@[noinline] def openFrame (r : @& U) (args : Array Value) (cur pos : @& U) : BaseIO Frame := fun w => (openPrim r args cur pos w).1
theorem openFrame_lists (r : U) (args : Array Value) (cur pos : U) (w : ST.Internal.Void IO.RealWorld) : Lists (· = (openFrame r args cur pos w).val.locals.ref) w (openFrame r args cur pos w).state := (openPrim r args cur pos w).2
/-- Is there an object for this frame (`Dict`, in the place after its variables)? -/
@[extern c inline "({ lean_object* a_ = ((lean_ref_object*)lean_ctor_get(#1, 0))->m_value; size_t n_ = lean_array_size(a_); lean_object* v_ = n_ < 2 ? lean_box(0) : lean_array_get_core(a_, n_ - 2); (uint8_t)(!lean_is_scalar(v_) && lean_ptr_tag(v_) == 13); })"]
private opaque frameObjPrim (fr : @& Frame) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Bool // o.state = w } := ⟨⟨false, w⟩, rfl⟩
@[inline] def hasFrameObj (fr : @& Frame) : BaseIO Bool := fun w => (frameObjPrim fr w).1
/-- It reads the cell of the variables: the world stays. -/
theorem hasFrameObj_state (fr : Frame) (w : ST.Internal.Void IO.RealWorld) : (hasFrameObj fr w).state = w := (frameObjPrim fr w).2
example : (Value.dict (Classical.choice inferInstance)).ctorIdx = 13 := rfl
/-- `c.set (some fr)`, for `curFrame`. -/
@[extern c inline "({ extern void* lp_pool_[8]; lean_object* c_ = (lean_object*)#1; lean_object* s_; if (lp_pool_[0]) { s_ = (lean_object*)lp_pool_[0]; lp_pool_[0] = *(void**)s_; lp_pool_[1] = (void*)((size_t)lp_pool_[1] - 1); s_->m_cs_sz = 16; } else s_ = lean_alloc_small_object(16); lean_set_st_header(s_, 1, 1); lean_inc(#2); lean_ctor_set(s_, 0, #2); \
  if (c_->m_other & 8) c_->m_other ^= 24; lean_object* o_ = ((lean_ref_object*)c_)->m_value; ((lean_ref_object*)c_)->m_value = s_; lean_dec(o_); lean_box(0); })"]
private opaque enterPrim (c : @& U) (fr : @& Frame) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Unit // Lists (· = c) w o.state } := ⟨⟨(), w⟩, .refl _ w⟩
@[noinline] def enterFrame (c : @& U) (fr : @& Frame) : BaseIO Unit := fun w => (enterPrim c fr w).1
theorem enterFrame_lists (c : U) (fr : Frame) (w : ST.Internal.Void IO.RealWorld) : Lists (· = c) w (enterFrame c fr w).state := (enterPrim c fr w).2
/-- `c.set fr.back`, for `curFrame`. -/
@[extern c inline "({ extern void* lp_pool_[8]; lean_object* c_ = (lean_object*)#1; lean_object* b_ = lean_ctor_get(#2, 4); lean_inc(b_); if (c_->m_other & 8) c_->m_other ^= 24; lean_object* o_ = ((lean_ref_object*)c_)->m_value; \
  ((lean_ref_object*)c_)->m_value = b_; if (!lean_is_scalar(o_)) { if (lean_is_exclusive(o_)) { lean_object* x_ = lean_ctor_get(o_, 0); if ((size_t)lp_pool_[1] < 64) { *(void**)o_ = lp_pool_[0]; lp_pool_[0] = o_; lp_pool_[1] = (void*)((size_t)lp_pool_[1] + 1); } else lean_free_object(o_); lean_dec(x_); } else lean_dec_ref(o_); } lean_box(0); })"]
private opaque leavePrim (c : @& U) (fr : @& Frame) (w : ST.Internal.Void IO.RealWorld) : { o : ST.Out IO.RealWorld Unit // Lists (· = c) w o.state } := ⟨⟨(), w⟩, .refl _ w⟩
@[noinline] def leaveFrame (c : @& U) (fr : @& Frame) : BaseIO Unit := fun w => (leavePrim c fr w).1
theorem leaveFrame_lists (c : U) (fr : Frame) (w : ST.Internal.Void IO.RealWorld) : Lists (· = c) w (leaveFrame c fr w).state := (leavePrim c fr w).2

structure TbData where
  frame : Frame
  pos : Nat
  next : Value
  /-- `tb_lasti` of a traceback made by a program. -/
  lasti : Option Int := none
instance : Nonempty TbData := ⟨⟨Classical.choice inferInstance, 0, .none, none⟩⟩

/-- How a block finished. -/
inductive Flow where
  | next | brk | cont
  /-- A trace function set `f_lineno`. -/
  | jump (line : Nat)
  | ret (v : Value)

/-- Suspended control stack of a generator, innermost first. -/
inductive K where
  | block (b : Block) (i : Nat)
  /-- `first`: no iteration has begun. -/
  | loop (p : Nat) (c : E) (body orelse : Block) (first : Bool)
  | for_ (p : Nat) (t : T) (it : Value) (body orelse : Block) (first : Bool)
  | with_ (p : Nat) (mgr exit : Value)
  /-- Running the body of a `try`. -/
  | try_ (hs : Array H) (orelse fin : Block) (star : Bool)
  /-- Running a handler or `else`; `finally` still to come. -/
  | fin (fin : Block)
  /-- Running a handler: restore this handled exception afterwards, unbind the name. -/
  | handler (saved : Value) (name : Option T)
  /-- Running a clause of `except*`: exception, clauses and next one, unhandled rest, new exceptions. -/
  | star (orig : Value) (hs : Array H) (i : Nat) (rest : Value) (raised : Array Value) (saved : Value) (name : Option T)
  /-- Running `finally`: then resume this outcome. -/
  | after (f : Except Value Flow)
  /-- Suspended bytecode; whether an exception is being handled, and whether something must run if the generator is dropped. -/
  | code (m : U) (handling needs : Bool)

inductive GenStatus where | created | suspended | running | done
  deriving BEq

structure GenState where
  frame : Frame
  stack : List K
  status : GenStatus
  name : String
  qual : String
  /-- Target receiving the value sent into the pending `yield`. -/
  target : Option T := none
  /-- Iterator delegated to by `yield from`/`await`. -/
  sub : Option Value := none
  /-- Handled exception inside the generator while suspended. -/
  exc : Value := .none
  ret : Value := .none
  /-- Position of the suspended statement. -/
  pos : Nat := 0
  guard : Option Guard := none
  /-- Holds what is needed to run pending `finally` blocks if the generator is dropped. -/
  owner : Option Guard := none
  /-- Async generators: firstiter hook called, finalizer hook, running step, closed. -/
  hooked : Bool := false
  finalizer : Value := .none
  running : Bool := false
  closed : Bool := false
  /-- `cr_origin`. -/
  origin : Value := .none
  /-- In the copy kept by the owner: the address of the original. -/
  addr : USize := 0
  /-- An asynchronous generator is given to the finalizer hook as the copy kept by the owner: both hold this cell, whose address is their `id()`. -/
  ident : Option (Cell Unit) := none
instance : Nonempty GenState := ⟨{ frame := Classical.choice inferInstance, stack := [], status := .done, name := "", qual := "" }⟩
instance : Nonempty FuncData := ⟨{ code := default, defaults := #[], caps := #[], globals := Classical.choice inferInstance, attrs := Classical.choice inferInstance, builtins := Classical.choice inferInstance }⟩

/-- Native iterators. -/
inductive Iter where
  | done
  | arr (a : Array Value) (i : Nat)
  | list (r : U) (i : Nat)
  | revList (r : U) (i : Nat)
  | str (s : String) (p : String.Pos.Raw)
  | range (cur step : Int) (left : Nat)
  /-- `kind` 0 keys, 1 values, 2 items, plus 3 in reverse order; `left` items are still expected. -/
  | dict (kind : Nat) (r : U) (i live left : Nat)
  /-- `reversed` on a sequence; `items` holds those of immutable ones. -/
  | revSeq (o : Value) (items : Option (Array Value)) (i : Int)
  | set (r : U) (i used : Nat)
  | map (f : Value) (its : Array Value)
  | filter (f it : Value)
  /-- `last` holds the items of the tuple given last: the next one is the same object when the program did not keep it. -/
  | zip (its : Array Value) (strict : Bool) (last : Cell (Array Value))
  | enum (it : Value) (n : Int) (last : Cell (Array Value))
  /-- Old-style iteration through `__getitem__`. -/
  | getitem (o : Value) (i : Int)
  | call (f sentinel : Value)
  /-- Awaitable of one async-generator step: 0 send, 1 throw, 2 close. -/
  | agen (g : Value) (mode : Nat) (v : Value)
  /-- `coroutine.__await__()` -/
  | coro (g : Value)
  /-- Iterator defined by a library module: its step, and the state it works on. -/
  | fn (step : M (Option Value)) (state : Cell (Array Value))
  /-- Iterator of a built-in type over `o`, an instance of a subclass, which lives as long as the iterator goes on; `it` is the cell of its place. -/
  | held (o : Value) (it : U)
  /-- `fn`, but as long as the iterator in front of the state has items, they are the next ones. -/
  | via (step : M (Option Value)) (state : Cell (Array Value))
instance : Inhabited Iter := ⟨.done⟩

example : (Iter.arr #[] 0).ctorIdx = 1 := rfl
example : (Iter.list (Classical.choice inferInstance) 0).ctorIdx = 2 := rfl
example : (Iter.str "" 0).ctorIdx = 4 := rfl
example : (Iter.range 0 0 0).ctorIdx = 5 := rfl
example : (Iter.dict 0 (Classical.choice inferInstance) 0 0 0).ctorIdx = 6 := rfl
example : (Iter.set (Classical.choice inferInstance) 0 0).ctorIdx = 8 := rfl
example : (Iter.zip #[] false (Classical.choice inferInstance)).ctorIdx = 11 := rfl
example : (Iter.enum .none 0 (Classical.choice inferInstance)).ctorIdx = 12 := rfl
example : (Iter.held .none (Classical.choice inferInstance)).ctorIdx = 18 := rfl
example : (Iter.via (pure none) (Classical.choice inferInstance)).ctorIdx = 19 := rfl
example : (Value.int 0).ctorIdx = 4 := rfl
example : (Value.lit "").ctorIdx = 7 := rfl
example : (Value.tuple #[]).ctorIdx = 11 := rfl
example : (Value.iter "" (Classical.choice inferInstance)).ctorIdx = 26 := rfl

/-- Has the iterator an item that `iterStep` can give? Only told for the simplest ones. -/
@[extern c inline "({ lean_object* t_ = ((lean_ref_object*)#1)->m_value; uint8_t y_ = 0; if (t_ && !lean_is_scalar(t_) && __builtin_expect(lean_ptr_tag(t_) == 18, 0)) t_ = ((lean_ref_object*)lean_ctor_get(t_, 1))->m_value; \
  if (t_ && !lean_is_scalar(t_) && lean_is_exclusive(t_)) { unsigned k_ = lean_ptr_tag(t_); \
  if (k_ == 1 || k_ == 2) { lean_object* a_ = lean_ctor_get(t_, 0); if (k_ == 2) a_ = a_->m_other & 1 ? 0 : ((lean_ref_object*)a_)->m_value; lean_object* i_ = lean_ctor_get(t_, 1); y_ = a_ && !lean_is_scalar(a_) && lean_is_scalar(i_) && lean_unbox(i_) < lean_array_size(a_); } \
  else if (k_ == 5) y_ = lean_is_scalar(lean_ctor_get(t_, 0)) && lean_is_scalar(lean_ctor_get(t_, 1)) && lean_is_scalar(lean_ctor_get(t_, 2)) && lean_unbox(lean_ctor_get(t_, 2)); } y_; })"]
private opaque iterReadyPrim (r : @& U) : BaseIO Bool
@[export lp_iter_ready] private def iterReadyC (r : U) : BaseIO Bool := iterReadyPrim r

-- writes: numbers: the iterator goes on referring to what it goes through; the cell `last` of `zip` and `enum` gets its mark at the end.
-- It keeps the tuple given first: while the program has it, the others are new (`lend`, Ops.lean).
-- `g_`: the items of a tuple, then those whose place they take, dropped last since that may run anything
@[extern c inline "({ extern lean_object* lp_iter_step(lean_object*, size_t); extern uint8_t lp_iter_ready(lean_object*); lean_object* x_ = lean_box(0); lean_object* g_[8]; size_t c_ = 0; lean_ref_object* L_ = 0; lean_object* t_ = ((lean_ref_object*)#1)->m_value; if (t_ && !lean_is_scalar(t_) && __builtin_expect(lean_ptr_tag(t_) == 18, 0)) t_ = ((lean_ref_object*)lean_ctor_get(t_, 1))->m_value; \
  if (t_ && !lean_is_scalar(t_) && lean_is_exclusive(t_)) { unsigned k_ = lean_ptr_tag(t_); \
  if (k_ == 1 || k_ == 2) { lean_object* a_ = lean_ctor_get(t_, 0); if (k_ == 2) a_ = a_->m_other & 1 ? 0 : ((lean_ref_object*)a_)->m_value; lean_object* i_ = lean_ctor_get(t_, 1); \
    if (a_ && !lean_is_scalar(a_) && lean_is_scalar(i_) && lean_unbox(i_) < lean_array_size(a_)) { x_ = lean_array_get_core(a_, lean_unbox(i_)); lean_inc(x_); lean_ctor_set(t_, 1, lean_box(lean_unbox(i_) + 1)); } } \
  else if (k_ == 5) { lean_object* c_ = lean_ctor_get(t_, 0); lean_object* s_ = lean_ctor_get(t_, 1); lean_object* n_ = lean_ctor_get(t_, 2); \
    if (lean_is_scalar(c_) && lean_is_scalar(s_) && lean_is_scalar(n_) && lean_unbox(n_)) { x_ = lean_alloc_ctor(4, 1, 0); lean_ctor_set(x_, 0, c_); lean_ctor_set(t_, 0, lean_int64_to_int(lean_scalar_to_int64(c_) + lean_scalar_to_int64(s_))); lean_ctor_set(t_, 2, lean_box(lean_unbox(n_) - 1)); } } \
  else if (k_ == 4) { lean_object* s_ = lean_ctor_get(t_, 0); lean_object* i_ = lean_ctor_get(t_, 1); if (lean_is_scalar(i_) && lean_unbox(i_) + 1 < lean_string_size(s_)) { char c_ = lean_string_cstr(s_)[lean_unbox(i_)]; \
    if ((uint8_t)c_ < 0x80) { x_ = lean_alloc_ctor(7, 1, 0); lean_ctor_set(x_, 0, lean_mk_string_unchecked(&c_, 1, 1)); lean_ctor_set(t_, 1, lean_box(lean_unbox(i_) + 1)); } } } \
  else if (k_ == 6) { lean_object* w_ = lean_ctor_get(t_, 0); lean_object* d_ = lean_ctor_get(t_, 1); lean_object* i_ = lean_ctor_get(t_, 2); lean_object* l_ = lean_ctor_get(t_, 4); lean_object* D_ = d_->m_other & 1 ? 0 : ((lean_ref_object*)d_)->m_value; \
    if (D_ && lean_is_scalar(w_) && lean_unbox(w_) < 3 && lean_is_scalar(i_) && lean_is_scalar(l_) && lean_unbox(l_) && lean_ctor_get(D_, 2) == lean_ctor_get(t_, 3)) { \
      lean_object* e_ = lean_ctor_get(D_, 0); size_t n_ = lean_array_size(e_), j_ = lean_unbox(i_); while (j_ < n_ && lean_array_get_core(e_, j_) == lean_box(0)) j_++; \
      if (j_ < n_) { lean_object* q_[2] = {lean_array_get_core(lean_ctor_get(D_, 6), j_), lean_array_get_core(e_, j_)}; lean_ctor_set(t_, 2, lean_box(j_ + 1)); lean_ctor_set(t_, 4, lean_box(lean_unbox(l_) - 1)); \
        if (lean_unbox(w_) == 2) { lean_object* p_ = lean_alloc_array(2, 2); for (int m_ = 0; m_ < 2; m_++) { lean_inc(q_[m_]); lean_array_set_core(p_, m_, q_[m_]); } x_ = lean_alloc_ctor(11, 1, 0); lean_ctor_set(x_, 0, p_); } \
        else { x_ = q_[lean_unbox(w_)]; lean_inc(x_); } } } } \
  else if (k_ == 8) { lean_object* d_ = lean_ctor_get(t_, 0); lean_object* i_ = lean_ctor_get(t_, 1); lean_object* D_ = d_->m_other & 1 ? 0 : ((lean_ref_object*)d_)->m_value; if (D_ && lean_is_scalar(i_) && lean_ctor_get(D_, 2) == lean_ctor_get(t_, 2)) { \
      lean_object* e_ = lean_ctor_get(D_, 0); size_t n_ = lean_array_size(e_), j_ = lean_unbox(i_); while (j_ < n_ && (size_t)lean_ctor_get(lean_array_get_core(e_, j_), 0) <= (size_t)lean_box(1)) j_++; \
      if (j_ < n_) { x_ = lean_ctor_get(lean_array_get_core(e_, j_), 0); lean_inc(x_); lean_ctor_set(t_, 1, lean_box(j_ + 1)); } } } \
  else if (k_ == 12 && #2 < 32) { lean_object* v_ = lean_ctor_get(t_, 0); lean_object* n_ = lean_ctor_get(t_, 1); if (lean_is_scalar(n_) && !lean_is_scalar(v_) && lean_ptr_tag(v_) == 26) { lean_object* y_ = ({ lean_object* z_ = lean_ctor_get(v_, 1); lean_inc(z_); lp_iter_step(z_, #2 + 1); }); \
      if (y_ != lean_box(0)) { lean_object* m_ = lean_alloc_ctor(4, 1, 0); lean_ctor_set(m_, 0, n_); g_[0] = m_; g_[1] = y_; c_ = 2; L_ = (lean_ref_object*)lean_ctor_get(t_, 2); lean_ctor_set(t_, 1, lean_int64_to_int(lean_scalar_to_int64(n_) + 1)); } } } \
  else if (k_ == 11 && !lean_ctor_get_uint8(t_, 2 * sizeof(void*))) { lean_object* a_ = lean_ctor_get(t_, 0); size_t n_ = lean_array_size(a_), j_ = n_; \
      while (j_ > 0 && n_ <= 8) { lean_object* v_ = lean_array_get_core(a_, n_ - j_); if (lean_is_scalar(v_) || lean_ptr_tag(v_) != 26 || !({ lean_object* z_ = lean_ctor_get(v_, 1); lean_inc(z_); lp_iter_ready(z_); })) break; j_--; } \
      if (n_ && j_ == 0) { for (; j_ < n_; j_++) { g_[j_] = ({ lean_object* z_ = lean_ctor_get(lean_array_get_core(a_, j_), 1); lean_inc(z_); lp_iter_step(z_, #2 + 1); }); if (g_[j_] == lean_box(0)) break; } \
        if (j_ == n_) { c_ = n_; L_ = (lean_ref_object*)lean_ctor_get(t_, 1); } else while (j_ > 0) lean_dec(g_[--j_]); } } \
  else if (k_ == 19 && #2 < 32) { lean_object* a_ = ((lean_ref_object*)lean_ctor_get(t_, 1))->m_value; if (a_ && lean_array_size(a_)) { lean_object* v_ = lean_array_get_core(a_, 0); if (!lean_is_scalar(v_) && lean_ptr_tag(v_) == 26) x_ = ({ lean_object* z_ = lean_ctor_get(v_, 1); lean_inc(z_); lp_iter_step(z_, #2 + 1); }); } } } \
  if (c_) { lean_object* p_ = L_->m_value; if (p_ && lean_is_exclusive(p_) && lean_array_size(p_) == c_) { for (size_t j_ = 0; j_ < c_; j_++) { lean_object* o_ = lean_array_get_core(p_, j_); lean_array_set_core(p_, j_, g_[j_]); g_[j_] = o_; } } \
      else { lean_object* o_ = lean_alloc_array(c_, c_); for (size_t j_ = 0; j_ < c_; j_++) lean_array_set_core(o_, j_, g_[j_]); if (p_ && lean_array_size(p_) == c_) { p_ = o_; L_ = 0; c_ = 0; } else { L_->m_value = o_; g_[0] = p_ ? p_ : lean_box(0); p_ = o_; c_ = 1; } } \
    if (L_) { if (L_->m_header.m_other & 8) L_->m_header.m_other ^= 24; lean_inc(p_); } x_ = lean_alloc_ctor(11, 1, 0); lean_ctor_set(x_, 0, p_); for (size_t j_ = 0; j_ < c_; j_++) lean_dec(g_[j_]); } x_; })"]
private opaque iterStepPrim (r : @& U) (level : USize) : BaseIO Value
/-- Next item of the usual iterators, which are moved on in place; `unbound` for all others, and at the end. A list, a dict or a set that C
may have changed (its mark, `Value.lean`) is one of the others. No Python code runs. An iterator that `zip` has twice may end between its two
items, as in CPython: the first is lost, and the general code finds the end. Of iterators of iterators, those below 32 levels are left to the general
code, which asks what is left of the stack. -/
@[noinline] def iterStep (r : @& U) : BaseIO Value := iterStepPrim r 0
-- for the calls in C above: an exported function owns what it is given
@[export lp_iter_step] private def iterStepC (r : U) (level : USize) : BaseIO Value := iterStepPrim r level

end LeanPython.VM
