/- Abstract syntax, shaped like Python's `ast` module. -/
import LeanPython.AST.Types
import LeanPython.VM.Fast
set_option autoImplicit false

namespace LeanPython.VM.Syn
export LeanPython.AST (BinOp UnaryOp BoolOp CmpOp)

/-- Source range: lines from 1, columns in UTF-8 bytes from 0. -/
structure Sp where
  l : Nat := 0
  c : Nat := 0
  el : Nat := 0
  ec : Nat := 0
  deriving Inhabited, BEq, Repr
/-- From the start of `a` to the end of `b`. -/
@[inline] def Sp.to (a b : Sp) : Sp := ⟨a.l, a.c, b.el, b.ec⟩

inductive Constant where
  | none_ | true_ | false_ | ellipsis
  | int (n : Int)
  | float_ (f : Float)
  | imaginary (f : Float)
  /-- Only in trees built by programs. -/
  | complex (re im : Float)
  | tuple (cs : List Constant)
  | frozenset (cs : List Constant)
  /-- `u` tells whether the literal had a `u` prefix. -/
  | string (s : String) (u : Bool := false)
  | bytes (b : ByteArray)
  deriving Inhabited

/-- The same constant, to the bit. -/
partial def Constant.same : Constant → Constant → Bool
  | .none_, .none_ | .true_, .true_ | .false_, .false_ | .ellipsis, .ellipsis => true
  | .int a, .int b => a == b
  | .float_ a, .float_ b | .imaginary a, .imaginary b => a.toBits == b.toBits
  | .complex a b, .complex c d => a.toBits == c.toBits && b.toBits == d.toBits
  | .tuple a, .tuple b | .frozenset a, .frozenset b => a.length == b.length && (a.zip b).all fun (x, y) => x.same y
  | .string a _, .string b _ => a == b
  | .bytes a, .bytes b => a == b
  | _, _ => false

mutual
inductive Expr where
  | name (n : String) (p : Sp)
  | constant (c : Constant) (p : Sp)
  | binOp (a : Expr) (op : BinOp) (b : Expr) (p : Sp)
  | unaryOp (op : UnaryOp) (a : Expr) (p : Sp)
  | boolOp (op : BoolOp) (es : List Expr) (p : Sp)
  | compare (a : Expr) (r : List (CmpOp × Expr)) (p : Sp)
  | call (f : Expr) (args : List Expr) (kws : List CallKeyword) (p : Sp)
  | attribute (o : Expr) (n : String) (p : Sp)
  | subscript (o i : Expr) (p : Sp)
  | starred (e : Expr) (p : Sp)
  | ifExp (c a b : Expr) (p : Sp)
  | lambda_ (a : Arguments) (b : Expr) (p : Sp)
  | listComp (e : Expr) (gs : List Comprehension) (p : Sp)
  | setComp (e : Expr) (gs : List Comprehension) (p : Sp)
  | dictComp (k v : Expr) (gs : List Comprehension) (p : Sp)
  | generatorExp (e : Expr) (gs : List Comprehension) (p : Sp)
  | await_ (e : Expr) (p : Sp)
  | yield_ (e : Option Expr) (p : Sp)
  | yieldFrom (e : Expr) (p : Sp)
  | fstring (ps : List Expr) (p : Sp)
  | formattedValue (e : Expr) (conv : Option Char) (spec : Option Expr) (p : Sp)
  | namedExpr (t v : Expr) (p : Sp)
  | slice (a b c : Option Expr) (p : Sp)
  | tuple (es : List Expr) (p : Sp)
  | list_ (es : List Expr) (p : Sp)
  | set_ (es : List Expr) (p : Sp)
  | dict (ps : List (Option Expr × Expr)) (p : Sp)
inductive Comprehension where
  | mk (target iter : Expr) (ifs : List Expr) (isAsync : Bool)
inductive Arg where
  | mk (name : String) (annotation : Option Expr) (p : Sp)
inductive Arguments where
  | mk (posOnlyArgs args : List Arg) (varArg : Option Arg) (kwOnlyArgs : List Arg) (kwDefaults : List (Option Expr)) (kwArg : Option Arg) (defaults : List Expr)
inductive CallKeyword where
  | mk (name : Option String) (value : Expr) (p : Sp)
end

instance : Inhabited Expr := ⟨.constant .none_ {}⟩
instance : Inhabited Arg := ⟨.mk "" none {}⟩
instance : Inhabited Arguments := ⟨.mk [] [] none [] [] none []⟩

inductive MatchPattern where
  | matchValue (e : Expr) (p : Sp)
  | matchSingleton (c : Constant) (p : Sp)
  | matchClass (c : Expr) (ps : List MatchPattern) (names : List String) (kps : List MatchPattern) (p : Sp)
  | matchSequence (ps : List MatchPattern) (p : Sp)
  | matchStar (n : Option String) (p : Sp)
  | matchMapping (ks : List Expr) (ps : List MatchPattern) (rest : Option String) (p : Sp)
  /-- `pattern as name`, a capture, or `_`. -/
  | matchAs (q : Option MatchPattern) (n : Option String) (p : Sp)
  | matchOr (ps : List MatchPattern) (p : Sp)
instance : Inhabited MatchPattern := ⟨.matchAs none none {}⟩

structure Alias where
  name : String
  asName : Option String
  p : Sp
  deriving Inhabited
structure WithItem where
  contextExpr : Expr
  optionalVars : Option Expr
/-- Kind 0 `T: bound`, 1 `*Ts`, 2 `**P`. -/
structure TypeParam where
  kind : Nat
  name : String
  bound : Option Expr
  p : Sp

mutual
inductive Stmt where
  | expr (e : Expr) (p : Sp)
  | assign (ts : List Expr) (v : Expr) (p : Sp)
  | augAssign (t : Expr) (op : BinOp) (v : Expr) (p : Sp)
  | annAssign (t a : Expr) (v : Option Expr) (simple : Bool) (p : Sp)
  | return_ (v : Option Expr) (p : Sp)
  | delete (ts : List Expr) (p : Sp)
  | raise_ (e c : Option Expr) (p : Sp)
  | assert_ (e : Expr) (m : Option Expr) (p : Sp)
  | import_ (as_ : List Alias) (p : Sp)
  | importFrom (m : Option String) (as_ : List Alias) (level : Nat) (p : Sp)
  | if_ (c : Expr) (a b : List Stmt) (p : Sp)
  | while_ (c : Expr) (b e : List Stmt) (p : Sp)
  | for_ (t it : Expr) (b e : List Stmt) (p : Sp)
  | asyncFor (t it : Expr) (b e : List Stmt) (p : Sp)
  | with_ (is_ : List WithItem) (b : List Stmt) (p : Sp)
  | asyncWith (is_ : List WithItem) (b : List Stmt) (p : Sp)
  | try_ (b : List Stmt) (hs : List ExceptHandler) (e f : List Stmt) (p : Sp)
  | tryStar_ (b : List Stmt) (hs : List ExceptHandler) (e f : List Stmt) (p : Sp)
  | functionDef (f : FunctionDef)
  | asyncFunctionDef (f : FunctionDef)
  | classDef (c : ClassDef)
  | global_ (ns : List String) (p : Sp)
  | nonlocal_ (ns : List String) (p : Sp)
  | pass_ (p : Sp)
  | break_ (p : Sp)
  | continue_ (p : Sp)
  | match_ (e : Expr) (cs : List MatchCase) (p : Sp)
  | typeAlias (n : Expr) (tps : List TypeParam) (v : Expr) (p : Sp)
inductive MatchCase where
  | mk (pattern : MatchPattern) (guard : Option Expr) (body : List Stmt)
inductive ExceptHandler where
  | mk (type_ : Option Expr) (name : Option String) (body : List Stmt) (p : Sp)
inductive FunctionDef where
  | mk (name : String) (args : Arguments) (body : List Stmt) (decos : List Expr) (returns : Option Expr) (tps : List TypeParam) (p : Sp)
inductive ClassDef where
  | mk (name : String) (bases : List Expr) (keywords : List CallKeyword) (body : List Stmt) (decos : List Expr) (tps : List TypeParam) (p : Sp)
end
instance : Inhabited Stmt := ⟨.pass_ {}⟩
instance : Inhabited ExceptHandler := ⟨.mk none none [] {}⟩

namespace Comprehension
def target : Comprehension → Expr | .mk t _ _ _ => t
def iter : Comprehension → Expr | .mk _ i _ _ => i
def ifs : Comprehension → List Expr | .mk _ _ is_ _ => is_
def isAsync : Comprehension → Bool | .mk _ _ _ a => a
end Comprehension
namespace Arg
def name : Arg → String | .mk n _ _ => n
def annotation : Arg → Option Expr | .mk _ a _ => a
def p : Arg → Sp | .mk _ _ s => s
end Arg
namespace Arguments
def posOnlyArgs : Arguments → List Arg | .mk p _ _ _ _ _ _ => p
def args : Arguments → List Arg | .mk _ a _ _ _ _ _ => a
def varArg : Arguments → Option Arg | .mk _ _ v _ _ _ _ => v
def kwOnlyArgs : Arguments → List Arg | .mk _ _ _ k _ _ _ => k
def kwDefaults : Arguments → List (Option Expr) | .mk _ _ _ _ d _ _ => d
def kwArg : Arguments → Option Arg | .mk _ _ _ _ _ k _ => k
def defaults : Arguments → List Expr | .mk _ _ _ _ _ _ d => d
end Arguments
namespace CallKeyword
def name : CallKeyword → Option String | .mk n _ _ => n
def value : CallKeyword → Expr | .mk _ v _ => v
def p : CallKeyword → Sp | .mk _ _ s => s
end CallKeyword
namespace MatchCase
def pattern : MatchCase → MatchPattern | .mk p _ _ => p
def guard : MatchCase → Option Expr | .mk _ g _ => g
def body : MatchCase → List Stmt | .mk _ _ b => b
end MatchCase
namespace ExceptHandler
def type_ : ExceptHandler → Option Expr | .mk t _ _ _ => t
def name : ExceptHandler → Option String | .mk _ n _ _ => n
def body : ExceptHandler → List Stmt | .mk _ _ b _ => b
def p : ExceptHandler → Sp | .mk _ _ _ s => s
end ExceptHandler
namespace FunctionDef
def name : FunctionDef → String | .mk n _ _ _ _ _ _ => n
def args : FunctionDef → Arguments | .mk _ a _ _ _ _ _ => a
def body : FunctionDef → List Stmt | .mk _ _ b _ _ _ _ => b
def decos : FunctionDef → List Expr | .mk _ _ _ d _ _ _ => d
def returns : FunctionDef → Option Expr | .mk _ _ _ _ r _ _ => r
def tps : FunctionDef → List TypeParam | .mk _ _ _ _ _ t _ => t
def p : FunctionDef → Sp | .mk _ _ _ _ _ _ s => s
end FunctionDef
namespace ClassDef
def name : ClassDef → String | .mk n _ _ _ _ _ _ => n
def bases : ClassDef → List Expr | .mk _ b _ _ _ _ _ => b
def keywords : ClassDef → List CallKeyword | .mk _ _ k _ _ _ _ => k
def body : ClassDef → List Stmt | .mk _ _ _ b _ _ _ => b
def decos : ClassDef → List Expr | .mk _ _ _ _ d _ _ => d
def tps : ClassDef → List TypeParam | .mk _ _ _ _ _ t _ => t
def p : ClassDef → Sp | .mk _ _ _ _ _ _ s => s
end ClassDef

def Expr.p : Expr → Sp
  | .name _ p | .constant _ p | .binOp _ _ _ p | .unaryOp _ _ p | .boolOp _ _ p | .compare _ _ p | .call _ _ _ p | .attribute _ _ p
  | .subscript _ _ p | .starred _ p | .ifExp _ _ _ p | .lambda_ _ _ p | .listComp _ _ p | .setComp _ _ p | .dictComp _ _ _ p
  | .generatorExp _ _ p | .await_ _ p | .yield_ _ p | .yieldFrom _ p | .fstring _ p | .formattedValue _ _ _ p | .namedExpr _ _ p
  | .slice _ _ _ p | .tuple _ p | .list_ _ p | .set_ _ p | .dict _ p => p
def Expr.withP (e : Expr) (p : Sp) : Expr :=
  match e with
  | .tuple es _ => .tuple es p | .generatorExp a b _ => .generatorExp a b p | e => e
def MatchPattern.p : MatchPattern → Sp
  | .matchValue _ p | .matchSingleton _ p | .matchClass _ _ _ _ p | .matchSequence _ p | .matchStar _ p | .matchMapping _ _ _ p | .matchAs _ _ p | .matchOr _ p => p
def Stmt.p : Stmt → Sp
  | .expr _ p | .assign _ _ p | .augAssign _ _ _ p | .annAssign _ _ _ _ p | .return_ _ p | .delete _ p | .raise_ _ _ p | .assert_ _ _ p
  | .import_ _ p | .importFrom _ _ _ p | .if_ _ _ _ p | .while_ _ _ _ p | .for_ _ _ _ _ p | .asyncFor _ _ _ _ p | .with_ _ _ p
  | .asyncWith _ _ p | .try_ _ _ _ _ p | .tryStar_ _ _ _ _ p | .global_ _ p | .nonlocal_ _ p | .pass_ p | .break_ p | .continue_ p
  | .match_ _ _ p | .typeAlias _ _ _ p => p
  | .functionDef f | .asyncFunctionDef f => f.p
  | .classDef c => c.p

-- ============================================================
-- Suspension points
-- ============================================================

mutual
/-- Does evaluating `e` in the current function run a `yield` (or an `await`, when `aw`)? -/
partial def hasYield (aw : Bool) : Expr → Bool
  | .yield_ .. | .yieldFrom .. => true
  | .await_ e _ => aw || hasYield aw e
  | .name .. | .constant .. => false
  | .binOp a _ b _ | .subscript a b _ | .namedExpr a b _ => hasYield aw a || hasYield aw b
  | .unaryOp _ a _ | .attribute a _ _ | .starred a _ => hasYield aw a
  | .boolOp _ es _ | .fstring es _ | .tuple es _ | .list_ es _ | .set_ es _ => es.any (hasYield aw)
  | .compare a r _ => hasYield aw a || r.any fun (_, e) => hasYield aw e
  | .call f as_ ks _ => hasYield aw f || as_.any (hasYield aw) || ks.any fun k => hasYield aw k.value
  | .ifExp a b c _ => hasYield aw a || hasYield aw b || hasYield aw c
  | .lambda_ a _ _ => a.defaults.any (hasYield aw) || a.kwDefaults.any fun d => d.any (hasYield aw)
  | .listComp e gs _ | .setComp e gs _ => (aw && hasYield aw e) || compYield aw gs
  | .dictComp k v gs _ => (aw && (hasYield aw k || hasYield aw v)) || compYield aw gs
  | .generatorExp _ gs _ => match gs with | g :: _ => hasYield aw g.iter | [] => false
  | .formattedValue e _ s _ => hasYield aw e || s.any (hasYield aw)
  | .slice a b c _ => a.any (hasYield aw) || b.any (hasYield aw) || c.any (hasYield aw)
  | .dict ps _ => ps.any fun (k, v) => k.any (hasYield aw) || hasYield aw v
partial def compYield (aw : Bool) (gs : List Comprehension) : Bool :=
  gs.any fun g => (aw && g.isAsync) || hasYield aw g.iter || (aw && g.ifs.any (hasYield aw))
end

mutual
partial def stmtsYield (aw : Bool) (ss : List Stmt) : Bool := ss.any (stmtYield aw)
partial def stmtYield (aw : Bool) : Stmt → Bool
  | .expr e _ => hasYield aw e
  | .assign ts v _ => ts.any (hasYield aw) || hasYield aw v
  | .augAssign t _ v _ => hasYield aw t || hasYield aw v
  | .annAssign t _ v _ _ => hasYield aw t || v.any (hasYield aw)
  | .return_ v _ => v.any (hasYield aw)
  | .delete ts _ => ts.any (hasYield aw)
  | .raise_ a b _ => a.any (hasYield aw) || b.any (hasYield aw)
  | .assert_ a b _ => hasYield aw a || b.any (hasYield aw)
  | .if_ c a b _ | .while_ c a b _ => hasYield aw c || stmtsYield aw a || stmtsYield aw b
  | .for_ t i a b _ => hasYield aw t || hasYield aw i || stmtsYield aw a || stmtsYield aw b
  | .asyncFor _ i a b _ => aw || hasYield aw i || stmtsYield aw a || stmtsYield aw b
  | .with_ is_ b _ => is_.any (fun i => hasYield aw i.contextExpr || i.optionalVars.any (hasYield aw)) || stmtsYield aw b
  | .asyncWith is_ b _ => aw || is_.any (fun i => hasYield aw i.contextExpr) || stmtsYield aw b
  | .try_ b hs e f _ | .tryStar_ b hs e f _ => stmtsYield aw b || hs.any (fun h => h.type_.any (hasYield aw) || stmtsYield aw h.body) || stmtsYield aw e || stmtsYield aw f
  | .functionDef f | .asyncFunctionDef f => f.decos.any (hasYield aw) || f.args.defaults.any (hasYield aw) || f.args.kwDefaults.any fun d => d.any (hasYield aw)
  | .classDef c => c.decos.any (hasYield aw) || c.bases.any (hasYield aw) || c.keywords.any fun k => hasYield aw k.value
  | .match_ e cs _ => hasYield aw e || cs.any fun c => c.guard.any (hasYield aw) || stmtsYield aw c.body
  | _ => false
end

end LeanPython.VM.Syn
