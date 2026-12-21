/- Resolved intermediate representation executed by the interpreter.
Names are resolved to frame slots at compile time. A slot holds either a value or, when
an inner function captures it, a cell shared with that function. -/
import LeanPython.VM.Value
import LeanPython.AST.Types
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

inductive CodeKind where | plain | gen | coro | agen
  deriving BEq, Inhabited

/-- Everything about a function except its body. Slots start with the positional
parameters, then keyword-only ones, `*args`, `**kwargs`. -/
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
  slotNames : Array String := #[]
  /-- Slots captured by inner functions. -/
  cells : Array Nat := #[]
  /-- Captured variables: slot in the enclosing frame, slot here. -/
  caps : Array (Nat × Nat) := #[]
  kind : CodeKind := .plain
  doc : Option String := none
  /-- Runs with the namespace of the frame that created it (annotations, class bodies). -/
  useNs : Bool := false
  deriving Inhabited

mutual
inductive E where
  | const (v : Value)
  | loc (i : Nat) (name : String)
  /-- Globals, then builtins. -/
  | glob (n : String)
  /-- Namespace dict, then the captured slot, then globals and builtins. -/
  | name (n : String) (slot : Option Nat)
  | tuple (es : Array E)
  | list (es : Array E)
  | set (es : Array E)
  | dict (ps : Array (Option E × E))
  | bin (op : BinOp) (a b : E)
  | un (op : UnaryOp) (a : E)
  | and_ (a b : E)
  | or_ (a b : E)
  | cmp (a : E) (rest : Array (CmpOp × E))
  | call (f : E) (args : Array E)
  | callX (f : E) (args : Array E) (kw : Array (Option String × E))
  | meth (o : E) (n : String) (args : Array E)
  | attr (o : E) (n : String)
  | sub (o i : E)
  | slice (a b c : E)
  | ite (c a b : E)
  | star (e : E)
  /-- Kind 0 list, 1 set, 2 dict. `fresh` slots are reset on entry. -/
  | comp (kind : Nat) (fresh : Array Nat) (gens : Array G) (elt val : E)
  | fstr (ps : Array E)
  | fmt (e : E) (conv : Option Char) (spec : Option E)
  | walrus (t : T) (e : E)
  | super0 (cls self : Nat)
  | fn (code : Code) (defaults : Array E) (kwDefaults : Array (Option E)) (ann : Option Code)
  /-- `cell` is the body's `__class__` slot. -/
  | cls (code : Code) (bases : Array E) (kw : Array (Option String × E)) (cell : Nat)
  | annDict (items : Array (String × E × String))
/-- `for t in it if …` -/
inductive G where
  | mk (t : T) (it : E) (ifs : Array E)
/-- Assignment target. -/
inductive T where
  | loc (i : Nat)
  | glob (n : String)
  | name (n : String)
  | attr (o : E) (n : String)
  | sub (o i : E)
  | seq (ts : Array T) (star : Option Nat)
inductive P where
  | val (e : E)
  | cls (c : E) (pos : Array P) (names : Array String) (pats : Array P)
  | wild
  | cap (t : T) (p : Option P)
  | or (ps : Array P)
  | seq (ps : Array P)
  | star (t : Option T)
  | map (keys : Array E) (pats : Array P) (rest : Option T)
inductive S where
  | expr (e : E)
  | assign (ts : Array T) (e : E)
  | aug (t : T) (op : BinOp) (e : E)
  | ret (e : E)
  | ite (c : E) (a b : Block)
  | loop (c : E) (body orelse : Block)
  | for_ (t : T) (it : E) (body orelse : Block)
  | with_ (ctx : E) (t : Option T) (body : Block)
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
  | brk
  | cont
  | yield_ (t : T) (e : E)
  | yieldFrom (t : T) (e : E) (await : Bool)
inductive H where
  | mk (type : Option E) (name : Option T) (body : Block)
inductive C where
  | mk (p : P) (guard : Option E) (body : Block)
/-- Statements with their line numbers; `susp` if a generator may suspend inside. -/
inductive Block where
  | mk (ss : Array S) (lines : Array Nat) (susp : Bool)
inductive Code where
  | mk (info : CodeInfo) (body : Block)
end

instance : Inhabited E := ⟨.const .none⟩
instance : Inhabited S := ⟨.pass⟩
instance : Inhabited T := ⟨.loc 0⟩
instance : Inhabited P := ⟨.wild⟩
instance : Inhabited Block := ⟨.mk #[] #[] false⟩
instance : Inhabited Code := ⟨.mk default default⟩
@[inline] def Code.info : Code → CodeInfo | .mk i _ => i
@[inline] def Code.body : Code → Block | .mk _ b => b
@[inline] def Block.susp : Block → Bool | .mk _ _ b => b
@[inline] def Block.size : Block → Nat | .mk ss _ _ => ss.size

-- ============================================================
-- Runtime structures built on code
-- ============================================================

structure FuncData where
  code : Code
  defaults : Array Value
  kwDefaults : Array (Option Value)
  caps : Array Value
  /-- `Dict` -/
  globals : U
  /-- `Dict` of assigned attributes; `__name__` etc. fall back to the code. -/
  attrs : U
  ann : Option Code := none
  /-- `Dict` namespace for `useNs` code and annotations. -/
  ns : Option U := none

structure Frame where
  locals : IO.Ref (Array Value)
  globals : U
  /-- Namespace dict for class bodies and modules. -/
  ns : Option U
  file : String
  names : Array String := #[]
  /-- Name of the running function. -/
  name : String := "<module>"
  /-- Calling frame, and the line it was executing. -/
  back : Option Frame := none
  callLine : Nat := 0
  /-- Namespace returned by a metaclass's `__prepare__` when it is not a plain dict. -/
  nsObj : Value := .unbound

/-- How a block finished. -/
inductive Flow where
  | next | brk | cont
  | ret (v : Value)

/-- Suspended control stack of a generator, innermost first. -/
inductive K where
  | block (b : Block) (i : Nat)
  | loop (c : E) (body orelse : Block)
  | for_ (t : T) (it : Value) (body orelse : Block)
  | with_ (mgr exit : Value)
  /-- Running the body of a `try`. -/
  | try_ (hs : Array H) (orelse fin : Block) (star : Bool)
  /-- Running a handler or `else`; `finally` still to come. -/
  | fin (fin : Block)
  /-- Running a handler: restore this handled exception afterwards, unbind the name. -/
  | handler (saved : Value) (name : Option T)
  /-- Running `finally`: then resume this outcome. -/
  | after (f : Except Value Flow)

inductive GenStatus where | created | suspended | running | done
  deriving BEq

structure GenState where
  frame : Frame
  stack : List K
  status : GenStatus
  name : String
  /-- Target receiving the value sent into the pending `yield`. -/
  target : Option T := none
  /-- Iterator delegated to by `yield from`/`await`. -/
  sub : Option Value := none
  /-- Handled exception inside the generator while suspended. -/
  exc : Value := .none
  ret : Value := .none
instance : Nonempty GenState := ⟨{ frame := ⟨Classical.choice inferInstance, Classical.choice inferInstance, none, "", #[], "", none, 0, .unbound⟩, stack := [], status := .done, name := "" }⟩
instance : Nonempty FuncData := ⟨{ code := default, defaults := #[], kwDefaults := #[], caps := #[], globals := Classical.choice inferInstance, attrs := Classical.choice inferInstance }⟩

/-- Native iterators. -/
inductive Iter where
  | done
  | arr (a : Array Value) (i : Nat)
  | list (r : U) (i : Nat)
  | revList (r : U) (i : Nat)
  | str (s : String) (p : String.Pos.Raw)
  | range (cur step : Int) (left : Nat)
  | dict (kind : Nat) (r : U) (i live : Nat)
  | set (r : U) (i used : Nat)
  | map (f : Value) (its : Array Value)
  | filter (f it : Value)
  | zip (its : Array Value) (strict : Bool)
  | enum (it : Value) (n : Int)
  /-- Old-style iteration through `__getitem__`. -/
  | getitem (o : Value) (i : Int)
  | call (f sentinel : Value)
  /-- Awaitable of one async-generator step: 0 send, 1 throw, 2 close. -/
  | agen (g : Value) (mode : Nat) (v : Value)
instance : Inhabited Iter := ⟨.done⟩

end LeanPython.VM
