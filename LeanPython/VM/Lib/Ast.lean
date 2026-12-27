/- `_ast`: node classes, and conversions between the syntax tree and Python objects. -/
import LeanPython.VM.Builtins
import LeanPython.VM.Mod
import LeanPython.VM.Bytecode.Fold
set_option autoImplicit false

namespace LeanPython.VM.AstMod
open Syn (Sp Expr Stmt Comprehension Arg Arguments CallKeyword MatchPattern Alias WithItem TypeParam MatchCase ExceptHandler FunctionDef ClassDef Constant)

/-- A kind of node of `Python.asdl`. -/
structure Kind where
  name : String
  /-- Sum type of a constructor. -/
  sum : String
  /-- Type and name of each field. -/
  fields : Array (String × String)
  /-- Has `lineno`, `col_offset`… -/
  located : Bool

def parseKinds : Array Kind := Id.run do
  let mut out := #[]
  let mut loc := false
  for l in pieces (include_str "../ast_nodes.txt") 10 do
    match pieces l 124 with
    | [n, s, f, a] =>
      if s == "AST" then loc := !a.isEmpty
      let fs := (pieces f 32).filterMap fun x => match pieces x 58 with | [t, n] => some (t, n) | _ => none
      out := out.push { name := n, sum := s, fields := fs.toArray, located := loc }
    | _ => pure ()
  return out

/-- Position: line, column, end line, end column. -/
structure Pos where
  l : Int := 0
  c : Int := 0
  el : Int := 0
  ec : Int := 0
  deriving Inhabited

/-- Tree halfway between the two forms. -/
inductive Nd where
  | none
  | node (kind : String) (fs : Array Nd) (p : Pos)
  | list (xs : Array Nd)
  | val (v : Value)
  /-- A constant with frozen sets in it, which only a value of its own can hold: a frozen set, or a tuple. -/
  | coll (set : Bool) (items : Array Nd)
instance : Inhabited Nd := ⟨.none⟩

initialize astT : Value ← mkCls "ast" "AST" (dict := true) (weak := true)
initialize kinds : Std.HashMap String (Kind × Value) ← do
  let mut m : Std.HashMap String (Kind × Value) := {}
  for k in parseKinds do
    let base := match m[k.sum]? with | some (_, c) => c | _ => astT
    let c ← mkType k.name (some base) "ast"
    setFlags c (dict := true) (weak := true)
    m := m.insert k.name (k, c)
  return m
def kindT (n : String) : Value := match kinds[n]? with | some (_, c) => c | none => astT
/-- The only instances of `Load`, `Add`… that the parser uses. -/
initialize singles : Std.HashMap String Value ← do
  let mut m : Std.HashMap String Value := {}
  for (n, k, c) in kinds.toList do
    if ["expr_context", "boolop", "operator", "unaryop", "cmpop"].contains k.sum then m := m.insert n (← mkObj c .none)
  return m

partial def toObj (n : Nd) (depth : Nat := 0) : M Value := match n with
  | .none => return .none
  | .val v => return v
  | .list xs => do mkList (← xs.mapM (toObj · depth))
  | .coll set xs => do
    let vs ← xs.mapM (toObj · depth)
    if set then return .fset (← mkU (← setOf vs)) else return .tuple vs
  | .node k fs p => do
    if depth > 10000 then raise "RecursionError" "maximum recursion depth exceeded during ast construction"
    if let some v := singles[k]? then return v
    let some (kd, c) := kinds[k]? | return .none
    let mut d := Dict.empty
    if let .cls r := c then let t := (← rdCls r).keys; d := t.like t.ks.size
    for h : i in [0:kd.fields.size] do d ← d.putStr kd.fields[i].2 (← toObj (fs[i]?.getD .none) (depth + 1))
    if kd.located then
      d ← d.putStr "lineno" (.int p.l)
      d ← d.putStr "col_offset" (.int p.c)
      d ← d.putStr "end_lineno" (.int p.el)
      d ← d.putStr "end_col_offset" (.int p.ec)
    let u ← mkU d
    if let .cls r := c then knownAttrs r u
    return .obj c u .none

-- ============================================================
-- Syntax tree → nodes
-- ============================================================

def pos (p : Sp) : Pos := ⟨p.l, p.c, p.el, p.ec⟩
def s (x : String) : Nd := .val (mkText x)
partial def konst (c : Constant) : Nd :=
  let rec sets : Constant → Bool | .frozenset _ => true | .tuple cs => cs.any sets | _ => false
  match c with
  | .frozenset cs => .coll true (cs.map konst).toArray
  | .tuple cs => if sets c then .coll false (cs.map konst).toArray else .val (Compile.constV c)
  | c => .val (Compile.constV c)
def op (n : String) : Nd := .node n #[] {}
def opt? {α : Type} (f : α → Nd) (o : Option α) : Nd := match o with | some x => f x | none => .none
def many {α : Type} (f : α → Nd) (l : List α) : Nd := .list (l.map f).toArray

def binName : LeanPython.AST.BinOp → String
  | .add => "Add" | .sub => "Sub" | .mult => "Mult" | .matMult => "MatMult" | .div => "Div" | .mod => "Mod" | .pow => "Pow" | .lShift => "LShift"
  | .rShift => "RShift" | .bitOr => "BitOr" | .bitXor => "BitXor" | .bitAnd => "BitAnd" | .floorDiv => "FloorDiv"
def unName : LeanPython.AST.UnaryOp → String | .invert => "Invert" | .not_ => "Not" | .uAdd => "UAdd" | .uSub => "USub"
def cmpName : LeanPython.AST.CmpOp → String
  | .eq => "Eq" | .notEq => "NotEq" | .lt => "Lt" | .ltE => "LtE" | .gt => "Gt" | .gtE => "GtE" | .is_ => "Is" | .isNot => "IsNot" | .in_ => "In" | .notIn => "NotIn"

mutual
/-- `d`: how deep the expression is. What is deeper than 10000 is left out: `toObj`, which starts from the same number, raises there. -/
partial def exAt (e : Expr) (ctx : String := "Load") (d : Nat := 0) : Nd :=
  if d > 10000 then .none else
  let ex (e : Expr) (ctx : String := "Load") : Nd := exAt e ctx (d + 1)
  let args := argsAt (d + 1)
  let comp := compAt (d + 1)
  let kw := kwAt (d + 1)
  let n (k : String) (fs : Array Nd) (p : Sp) : Nd := .node k fs (pos p)
  match e with
  | .name i p => n "Name" #[s i, op ctx] p
  | .constant c p => n "Constant" #[konst c, match c with | .string _ true => s "u" | _ => .none] p
  | .binOp a o b p => n "BinOp" #[ex a, op (binName o), ex b] p
  | .unaryOp o a p => n "UnaryOp" #[op (unName o), ex a] p
  | .boolOp o es p => n "BoolOp" #[op (if o == .and_ then "And" else "Or"), many ex es] p
  | .compare a r p => n "Compare" #[ex a, many (op ∘ cmpName ∘ Prod.fst) r, many (fun x => ex x.2) r] p
  | .call f a k p => n "Call" #[ex f, many ex a, many kw k] p
  | .attribute o a p => n "Attribute" #[ex o, s a, op ctx] p
  | .subscript o i p => n "Subscript" #[ex o, ex i, op ctx] p
  | .starred e p => n "Starred" #[ex e ctx, op ctx] p
  | .ifExp c a b p => n "IfExp" #[ex c, ex a, ex b] p
  | .lambda_ a b p => n "Lambda" #[args a, ex b] p
  | .listComp e g p => n "ListComp" #[ex e, many comp g] p
  | .setComp e g p => n "SetComp" #[ex e, many comp g] p
  | .dictComp k v g p => n "DictComp" #[ex k, ex v, many comp g] p
  | .generatorExp e g p => n "GeneratorExp" #[ex e, many comp g] p
  | .await_ e p => n "Await" #[ex e] p
  | .yield_ e p => n "Yield" #[opt? ex e] p
  | .yieldFrom e p => n "YieldFrom" #[ex e] p
  | .fstring es p => n "JoinedStr" #[many ex es] p
  | .formattedValue e c f p => n "FormattedValue" #[ex e, .val (.int (match c with | some c => c.toNat | none => -1)), opt? ex f] p
  | .namedExpr t v p => n "NamedExpr" #[ex t "Store", ex v] p
  | .slice a b c p => n "Slice" #[opt? ex a, opt? ex b, opt? ex c] p
  | .tuple es p => n "Tuple" #[many (ex · ctx) es, op ctx] p
  | .list_ es p => n "List" #[many (ex · ctx) es, op ctx] p
  | .set_ es p => n "Set" #[many ex es] p
  | .dict ps p => n "Dict" #[many (fun x => opt? ex x.1) ps, many (fun x => ex x.2) ps] p
partial def compAt (d : Nat) : Comprehension → Nd
  | .mk t i fs a =>
    let ex (e : Expr) (ctx : String := "Load") : Nd := exAt e ctx d
    .node "comprehension" #[ex t "Store", ex i, many ex fs, .val (.int (if a then 1 else 0))] {}
partial def arg_At (d : Nat) : Arg → Nd
  | .mk n a p => .node "arg" #[s n, opt? (exAt · "Load" d) a, .none] (pos p)
partial def argsAt (d : Nat) : Arguments → Nd
  | .mk po a v ko kd k ds =>
    let ex (e : Expr) : Nd := exAt e "Load" d
    let arg_ := arg_At d
    .node "arguments" #[many arg_ po, many arg_ a, opt? arg_ v, many arg_ ko, many (opt? ex) kd, opt? arg_ k, many ex ds] {}
partial def kwAt (d : Nat) : CallKeyword → Nd
  | .mk n v p => .node "keyword" #[opt? s n, exAt v "Load" d] (pos p)
end

/-- The number that the depth of expressions is counted from: more than 0 on a short stack. -/
class Start where
  d : Nat
variable [Start]
def ex (e : Expr) (ctx : String := "Load") : Nd := exAt e ctx Start.d
def args (a : Arguments) : Nd := argsAt Start.d a
def kw (k : CallKeyword) : Nd := kwAt Start.d k

partial def pat (q : MatchPattern) : Nd :=
  let n (k : String) (fs : Array Nd) (p : Sp) : Nd := .node k fs (pos p)
  match q with
  | .matchValue e p => n "MatchValue" #[ex e] p
  | .matchSingleton c p => n "MatchSingleton" #[.val (Compile.constV c)] p
  | .matchClass c ps ns ks p => n "MatchClass" #[ex c, many pat ps, many s ns, many pat ks] p
  | .matchSequence ps p => n "MatchSequence" #[many pat ps] p
  | .matchStar m p => n "MatchStar" #[opt? s m] p
  | .matchMapping ks ps r p => n "MatchMapping" #[many ex ks, many pat ps, opt? s r] p
  | .matchAs q m p => n "MatchAs" #[opt? pat q, opt? s m] p
  | .matchOr ps p => n "MatchOr" #[many pat ps] p

def tparam (t : TypeParam) : Nd :=
  if t.kind == 0 then .node "TypeVar" #[s t.name, opt? ex t.bound] (pos t.p)
  else .node (if t.kind == 1 then "TypeVarTuple" else "ParamSpec") #[s t.name] (pos t.p)

mutual
partial def st (x : Stmt) : Nd :=
  let n (k : String) (fs : Array Nd) (p : Sp) : Nd := .node k fs (pos p)
  let as (a : Alias) : Nd := .node "alias" #[s a.name, opt? s a.asName] (pos a.p)
  let wi (w : WithItem) : Nd := .node "withitem" #[ex w.contextExpr, opt? (ex · "Store") w.optionalVars] {}
  match x with
  | .expr e p => n "Expr" #[ex e] p
  | .assign ts v p => n "Assign" #[many (ex · "Store") ts, ex v, .none] p
  | .augAssign t o v p => n "AugAssign" #[ex t "Store", op (binName o), ex v] p
  | .annAssign t a v b p => n "AnnAssign" #[ex t "Store", ex a, opt? ex v, .val (.int (if b then 1 else 0))] p
  | .return_ v p => n "Return" #[opt? ex v] p
  | .delete ts p => n "Delete" #[many (ex · "Del") ts] p
  | .raise_ a b p => n "Raise" #[opt? ex a, opt? ex b] p
  | .assert_ a b p => n "Assert" #[ex a, opt? ex b] p
  | .import_ a p => n "Import" #[many as a] p
  | .importFrom m a l p => n "ImportFrom" #[opt? s m, many as a, .val (.int l)] p
  | .if_ c a b p => n "If" #[ex c, many st a, many st b] p
  | .while_ c a b p => n "While" #[ex c, many st a, many st b] p
  | .for_ t i a b p => n "For" #[ex t "Store", ex i, many st a, many st b, .none] p
  | .asyncFor t i a b p => n "AsyncFor" #[ex t "Store", ex i, many st a, many st b, .none] p
  | .with_ w b p => n "With" #[many wi w, many st b, .none] p
  | .asyncWith w b p => n "AsyncWith" #[many wi w, many st b, .none] p
  | .try_ b h e f p => n "Try" #[many st b, many handler h, many st e, many st f] p
  | .tryStar_ b h e f p => n "TryStar" #[many st b, many handler h, many st e, many st f] p
  | .functionDef f => fdef "FunctionDef" f
  | .asyncFunctionDef f => fdef "AsyncFunctionDef" f
  | .classDef c => n "ClassDef" #[s c.name, many ex c.bases, many kw c.keywords, many st c.body, many ex c.decos, many tparam c.tps] c.p
  | .global_ ns p => n "Global" #[many s ns] p
  | .nonlocal_ ns p => n "Nonlocal" #[many s ns] p
  | .pass_ p => n "Pass" #[] p
  | .break_ p => n "Break" #[] p
  | .continue_ p => n "Continue" #[] p
  | .match_ e cs p => n "Match" #[ex e, many (fun c => .node "match_case" #[pat c.pattern, opt? ex c.guard, many st c.body] {}) cs] p
  | .typeAlias a t v p => n "TypeAlias" #[ex a "Store", many tparam t, ex v] p
partial def fdef (k : String) (f : FunctionDef) : Nd :=
  .node k #[s f.name, args f.args, many st f.body, many ex f.decos, opt? ex f.returns, .none, many tparam f.tps] (pos f.p)
partial def handler (h : ExceptHandler) : Nd :=
  .node "ExceptHandler" #[opt? ex h.type_, opt? s h.name, many st h.body] (pos h.p)
end

-- ============================================================
-- Objects → nodes
-- ============================================================

def intOf (v : Value) : M Int := do
  match v.prim with
  | .int n =>
    if n > 0x7FFFFFFF || n < -0x80000000 then raise "OverflowError" "Python int too large to convert to C int"
    return n
  | .bool b => return if b then 1 else 0
  | _ => valueError s!"invalid integer value: {← reprV v}"

mutual
/-- Read a value of ASDL type `ty`. -/
partial def ofObj (ty : String) (v : Value) : M Nd := do
  match ty with
  | "constant" => return .val v
  | "int" => return .val (.int (← intOf v))
  | "identifier" => match v with
    | .str _ | .wide _ => return .val v
    | .none => return .none
    | _ => typeError "AST identifier must be of type str"
  | "string" => match v with
    | .str _ | .wide _ | .bytes _ => return .val v
    | _ => typeError "AST string must be of type str"
  | _ =>
    let some (k, _) := kinds[ty]? | raise "SystemError" s!"unknown node type {ty}"
    if v matches .none then if (← hasCons ty) then return .none
    let p ← if k.located then deeper ty (position ty v) else pure {}
    if !(← hasCons ty) then return .node ty (← fields k v) p
    for c in parseOrder ty do
      if ← isInstance v (kindT c.name) then return .node c.name (← fields c v) p
    typeError s!"expected some sort of {ty}, but got {← reprV v}"
where
  parseOrder (ty : String) : Array Kind := sums[ty]?.getD #[]
  hasCons (ty : String) : M Bool := return sums.contains ty
  sums : Std.HashMap String (Array Kind) := sumTab
partial def position (owner : String) (v : Value) : M Pos := do
  let need (n : String) : M Int := do match ← tryAttr v n with
    | some x => intOf x
    | none => typeError s!"required field \"{n}\" missing from {owner}"
  let l ← need "lineno"
  let c ← need "col_offset"
  let opt (n : String) (d : Int) : M Int := do match ← tryAttr v n with
    | some .none | none =>
      if ["pattern", "type_param"].contains owner then typeError s!"required field \"{n}\" missing from {owner}"
      return d
    | some x => intOf x
  let el ← opt "end_lineno" l
  return ⟨l, c, el, ← opt "end_col_offset" c⟩
partial def fields (k : Kind) (v : Value) : M (Array Nd) := do
  let mut out := #[]
  for (t, n) in k.fields do
    let x ← tryAttr v n
    if t.endsWith "*" then
      match x with
      | none => out := out.push (.list #[])
      | some x =>
        let .list l := x.prim | typeError s!"{k.name} field \"{n}\" must be a list, not a {← typeName x}"
        let size := (← rdList l).size
        let mut ys := #[]
        for i in [0:size] do
          let some y := (← rdList l)[i]? | raise "RuntimeError" s!"{k.name} field \"{n}\" changed size during iteration"
          ys := ys.push (← deeper k.name (ofObj (t.dropEnd 1).toString y))
          if (← rdList l).size != size then raise "RuntimeError" s!"{k.name} field \"{n}\" changed size during iteration"
        out := out.push (.list ys)
    else if t.endsWith "?" then
      match x with
      | none | some .none => out := out.push .none
      | some x => out := out.push (← deeper k.name (ofObj (t.dropEnd 1).toString x))
    else
      let some x := x | typeError s!"required field \"{n}\" missing from {k.name}"
      let y ← deeper k.name (ofObj t x)
      if y matches .none then valueError s!"field '{n}' is required for {k.name}"
      out := out.push y
  return out
partial def deeper {α : Type} (name : String) (act : M α) : M α := do
  recurse s!" while traversing '{name}' node" act
partial def sumTab : Std.HashMap String (Array Kind) := parseKinds.foldl (fun m k => if k.sum == "AST" then m else m.insert k.sum ((m[k.sum]?.getD #[]).push k)) {}
end

-- ============================================================
-- Nodes → syntax tree, with the checks of `Python/ast.c`
-- ============================================================

def sp (p : Pos) : M Sp := do
  if p.l > p.el then valueError s!"AST node line range ({p.l}, {p.el}) is not valid"
  if (p.l < 0 && p.el != p.l) || (p.c < 0 && p.c != p.ec) then valueError s!"AST node column range ({p.c}, {p.ec}) for line range ({p.l}, {p.el}) is not valid"
  if p.l == p.el && p.c > p.ec then valueError s!"line {p.l}, column {p.c}-{p.ec} is not a valid range"
  return ⟨p.l.toNat, p.c.toNat, p.el.toNat, p.ec.toNat⟩

def okName (n : String) : M String := do
  if ["None", "True", "False"].contains n then valueError s!"identifier field can't represent '{n}' constant"
  return n
def capture (n : String) : M String := do
  if n == "_" then valueError "can't capture name '_' in patterns"
  okName n

def items : Nd → List Nd | .list xs => xs.toList | _ => []
def str1 : Nd → String | .val (.str x) | .val (.wide x) => x | _ => ""
def int1 : Nd → Int | .val (.int n) => n | _ => 0
def kindOf : Nd → String | .node k .. => k | _ => ""
def isNone_ : Nd → Bool | .none => true | _ => false
def mayStr (n : Nd) : Option String := if isNone_ n then none else some (str1 n)
def nonempty (l : Nd) (what owner : String) : M Unit := do if (items l).isEmpty then valueError s!"empty {what} on {owner}"

partial def constant (v : Value) : M Constant := do
  match v with
  | .none => return .none_
  | .bool b => return if b then .true_ else .false_
  | .int n => return .int n
  | .float f => return .float_ f
  | .complex a b => return .complex a b
  | .str x | .wide x => return .string x
  | .bytes b => return .bytes b
  | .tuple xs => return .tuple (← xs.toList.mapM constant)
  | .fset .. => return .frozenset (← (← toArr v).toList.mapM constant)
  | .ellipsis => return .ellipsis
  | _ => typeError s!"got an invalid type in Constant: {← typeName v}"

def binOf (n : String) : LeanPython.AST.BinOp := match n with
  | "Add" => .add | "Sub" => .sub | "Mult" => .mult | "MatMult" => .matMult | "Div" => .div | "Mod" => .mod | "Pow" => .pow | "LShift" => .lShift
  | "RShift" => .rShift | "BitOr" => .bitOr | "BitXor" => .bitXor | "BitAnd" => .bitAnd | _ => .floorDiv
def cmpOf (n : String) : LeanPython.AST.CmpOp := match n with
  | "Eq" => .eq | "NotEq" => .notEq | "Lt" => .lt | "LtE" => .ltE | "Gt" => .gt | "GtE" => .gtE | "Is" => .is_ | "IsNot" => .isNot | "In" => .in_ | _ => .notIn

mutual
partial def toExpr (n : Nd) (ctx : String := "Load") : M Expr := do
  let .node k f p := n | valueError "None disallowed in expression list"
  let p ← sp p
  let actual := match k with
    | "Name" => kindOf (f.getD 1 .none) | "Attribute" | "Subscript" => kindOf (f.getD 2 .none) | "Starred" | "List" | "Tuple" => kindOf (f.getD 1 .none) | _ => ""
  if k == "Name" then discard <| okName (str1 (f.getD 0 .none))
  if actual.isEmpty then
    if ctx != "Load" then valueError s!"expression which can't be assigned to in {ctx} context"
  else if actual != ctx then valueError s!"expression must have {ctx} context but has {actual} instead"
  let gens (i : Nat) : M (List Comprehension) := do
    if (items (f.getD i .none)).isEmpty then valueError "comprehension with no generators"
    (items (f.getD i .none)).mapM toComp
  match k with
  | "Name" => return .name (str1 (f.getD 0 .none)) p
  | "Constant" =>
    let .val v := (f.getD 0 .none) | return .constant .none_ p
    match ← constant v with
    | .string x _ => return .constant (.string x (!isNone_ (f.getD 1 .none))) p
    | c => return .constant c p
  | "BoolOp" =>
    if (items (f.getD 1 .none)).length < 2 then valueError "BoolOp with less than 2 values"
    return .boolOp (if kindOf (f.getD 0 .none) == "And" then .and_ else .or_) (← exprs (f.getD 1 .none)) p
  | "BinOp" => return .binOp (← toExpr (f.getD 0 .none)) (binOf (kindOf (f.getD 1 .none))) (← toExpr (f.getD 2 .none)) p
  | "UnaryOp" => return .unaryOp (match kindOf (f.getD 0 .none) with | "Invert" => .invert | "Not" => .not_ | "UAdd" => .uAdd | _ => .uSub) (← toExpr (f.getD 1 .none)) p
  | "Lambda" => return .lambda_ (← toArgs (f.getD 0 .none)) (← toExpr (f.getD 1 .none)) p
  | "IfExp" => return .ifExp (← toExpr (f.getD 0 .none)) (← toExpr (f.getD 1 .none)) (← toExpr (f.getD 2 .none)) p
  | "Dict" =>
    if (items (f.getD 0 .none)).length != (items (f.getD 1 .none)).length then valueError "Dict doesn't have the same number of keys as values"
    let ks ← (items (f.getD 0 .none)).mapM mayExpr
    return .dict (ks.zip (← exprs (f.getD 1 .none))) p
  | "Set" => return .set_ (← exprs (f.getD 0 .none)) p
  | "ListComp" => let g ← gens 1; return .listComp (← toExpr (f.getD 0 .none)) g p
  | "SetComp" => let g ← gens 1; return .setComp (← toExpr (f.getD 0 .none)) g p
  | "GeneratorExp" => let g ← gens 1; return .generatorExp (← toExpr (f.getD 0 .none)) g p
  | "DictComp" => let g ← gens 2; return .dictComp (← toExpr (f.getD 0 .none)) (← toExpr (f.getD 1 .none)) g p
  | "Yield" => return .yield_ (← mayExpr (f.getD 0 .none)) p
  | "YieldFrom" => return .yieldFrom (← toExpr (f.getD 0 .none)) p
  | "Await" => return .await_ (← toExpr (f.getD 0 .none)) p
  | "Compare" =>
    if (items (f.getD 2 .none)).isEmpty then valueError "Compare with no comparators"
    if (items (f.getD 2 .none)).length != (items (f.getD 1 .none)).length then valueError "Compare has a different number of comparators and operands"
    let r ← exprs (f.getD 2 .none)
    return .compare (← toExpr (f.getD 0 .none)) (((items (f.getD 1 .none)).map fun o => cmpOf (kindOf o)).zip r) p
  | "Call" => return .call (← toExpr (f.getD 0 .none)) (← exprs (f.getD 1 .none)) (← (items (f.getD 2 .none)).mapM toKw) p
  | "JoinedStr" => return .fstring (← exprs (f.getD 0 .none)) p
  | "FormattedValue" =>
    let c := int1 (f.getD 1 .none)
    return .formattedValue (← toExpr (f.getD 0 .none)) (if c < 0 then none else some (Char.ofNat c.toNat)) (← mayExpr (f.getD 2 .none)) p
  | "Attribute" => return .attribute (← toExpr (f.getD 0 .none)) (str1 (f.getD 1 .none)) p
  | "Subscript" => let i ← toExpr (f.getD 1 .none); return .subscript (← toExpr (f.getD 0 .none)) i p
  | "Starred" => return .starred (← toExpr (f.getD 0 .none) ctx) p
  | "Slice" => return .slice (← mayExpr (f.getD 0 .none)) (← mayExpr (f.getD 1 .none)) (← mayExpr (f.getD 2 .none)) p
  | "List" => return .list_ (← exprs (f.getD 0 .none) ctx) p
  | "Tuple" => return .tuple (← exprs (f.getD 0 .none) ctx) p
  | "NamedExpr" =>
    if kindOf (f.getD 0 .none) != "Name" then typeError "NamedExpr target must be a Name"
    let v ← toExpr (f.getD 1 .none)
    let .node _ tf tp := (f.getD 0 .none) | return default
    return .namedExpr (.name (str1 (tf.getD 0 .none)) (← sp tp)) v p
  | _ => raise "SystemError" "unexpected expression"
partial def mayExpr (n : Nd) : M (Option Expr) := do if isNone_ n then return none else return some (← toExpr n)
partial def exprs (l : Nd) (ctx : String := "Load") : M (List Expr) := (items l).mapM (toExpr · ctx)
partial def toComp (n : Nd) : M Comprehension := do
  let .node _ f _ := n | valueError "None disallowed in expression list"
  return .mk (← toExpr (f.getD 0 .none) "Store") (← toExpr (f.getD 1 .none)) (← exprs (f.getD 2 .none)) (int1 (f.getD 3 .none) != 0)
partial def toKw (n : Nd) : M CallKeyword := do
  let .node _ f p := n | valueError "None disallowed in expression list"
  let v ← toExpr (f.getD 1 .none)
  return .mk (mayStr (f.getD 0 .none)) v ⟨p.l.toNat, p.c.toNat, p.el.toNat, p.ec.toNat⟩
partial def toArg (check : Bool) (n : Nd) : M Arg := do
  let .node _ f p := n | valueError "None disallowed in expression list"
  let q ← if check then sp p else pure ⟨p.l.toNat, p.c.toNat, p.el.toNat, p.ec.toNat⟩
  return .mk (str1 (f.getD 0 .none)) (← mayExpr (f.getD 1 .none)) q
partial def toArgs (n : Nd) : M Arguments := do
  let .node _ f _ := n | return default
  let po ← (items (f.getD 0 .none)).mapM (toArg true)
  let ar ← (items (f.getD 1 .none)).mapM (toArg true)
  let v ← if isNone_ (f.getD 2 .none) then pure none else some <$> toArg false (f.getD 2 .none)
  let ko ← (items (f.getD 3 .none)).mapM (toArg true)
  let kr ← if isNone_ (f.getD 5 .none) then pure none else some <$> toArg false (f.getD 5 .none)
  if (items (f.getD 6 .none)).length > po.length + ar.length then valueError "more positional defaults than args on arguments"
  if (items (f.getD 4 .none)).length != ko.length then valueError "length of kwonlyargs is not the same as kw_defaults on arguments"
  let d ← exprs (f.getD 6 .none)
  return .mk po ar v ko (← (items (f.getD 4 .none)).mapM mayExpr) kr d
end

def isNum (e : Expr) (real imag : Bool) : Bool := match e with
  | .constant (.int _) _ | .constant (.float_ _) _ => real
  | .constant (.complex ..) _ | .constant (.imaginary _) _ => imag
  | _ => false
def isNeg (e : Expr) (real imag : Bool) : Bool := match e with | .unaryOp .uSub a _ => isNum a real imag | _ => false

def matchVal (n : Nd) : M Expr := do
  let e ← toExpr n
  match e with
  | .constant c _ => match c with
    | .int _ | .float_ _ | .bytes _ | .complex .. | .imaginary _ | .string .. => return e
    | _ => valueError "unexpected constant inside of a literal pattern"
  | .attribute .. | .fstring .. => return e
  | .unaryOp .. => if isNeg e true true then return e
  | .binOp a o b _ => if (o == .add || o == .sub) && (isNum a true false || isNeg a true false) && isNum b false true then return e
  | _ => pure ()
  valueError "patterns may only match literals and attribute lookups"

partial def toPat (n : Nd) (star : Bool := false) : M MatchPattern := do
  let .node k f p := n | valueError "None disallowed in expression list"
  let p ← sp p
  let pats (i : Nat) (star : Bool := false) := (items (f.getD i .none)).mapM (toPat · star)
  match k with
  | "MatchValue" => return .matchValue (← matchVal (f.getD 0 .none)) p
  | "MatchSingleton" => match (f.getD 0 .none) with
    | .val .none => return .matchSingleton .none_ p
    | .val (.bool b) => return .matchSingleton (if b then .true_ else .false_) p
    | _ => valueError "MatchSingleton can only contain True, False and None"
  | "MatchSequence" => return .matchSequence (← pats 0 true) p
  | "MatchMapping" =>
    if (items (f.getD 0 .none)).length != (items (f.getD 1 .none)).length then valueError "MatchMapping doesn't have the same number of keys as patterns"
    let r ← (mayStr (f.getD 2 .none)).mapM capture
    let ks ← (items (f.getD 0 .none)).mapM fun k => do match k with
      | .node "Constant" kf _ => match (kf.getD 0 .none) with
        | .val .none | .val (.bool _) => toExpr k
        | _ => matchVal k
      | _ => matchVal k
    return .matchMapping ks (← pats 1) r p
  | "MatchClass" =>
    if (items (f.getD 2 .none)).length != (items (f.getD 3 .none)).length then valueError "MatchClass doesn't have the same number of keyword attributes as patterns"
    let c ← toExpr (f.getD 0 .none)
    let rec plain : Expr → Bool | .name .. => true | .attribute o _ _ => plain o | _ => false
    if !plain c then valueError "MatchClass cls field can only contain Name or Attribute nodes."
    let ns ← (items (f.getD 2 .none)).mapM (okName ∘ str1)
    let ps ← pats 1
    return .matchClass c ps ns (← pats 3) p
  | "MatchStar" =>
    if !star then valueError "can't use MatchStar here"
    return .matchStar (← (mayStr (f.getD 0 .none)).mapM capture) p
  | "MatchAs" =>
    let m ← (mayStr (f.getD 1 .none)).mapM capture
    if isNone_ (f.getD 0 .none) then return .matchAs none m p
    if m.isNone then valueError "MatchAs must specify a target name if a pattern is given"
    return .matchAs (some (← toPat (f.getD 0 .none))) m p
  | "MatchOr" =>
    if (items (f.getD 0 .none)).length < 2 then valueError "MatchOr requires at least 2 patterns"
    return .matchOr (← pats 0) p
  | _ => raise "SystemError" "unexpected pattern"

def toTp (n : Nd) : M TypeParam := do
  let .node k f p := n | valueError "None disallowed in expression list"
  let p ← sp p
  let name ← okName (str1 (f.getD 0 .none))
  return { kind := match k with | "TypeVar" => 0 | "TypeVarTuple" => 1 | _ => 2, name, bound := ← if k == "TypeVar" then mayExpr (f.getD 1 .none) else pure none, p }

mutual
partial def body (l : Nd) (owner : String) : M (List Stmt) := do nonempty l "body" owner; stmts l
partial def stmts (l : Nd) : M (List Stmt) := (items l).mapM toStmt
partial def toStmt (n : Nd) : M Stmt := do
  let .node k f p := n | valueError "None disallowed in statement list"
  let p ← sp p
  let withs : M (List WithItem × List Stmt) := do
    nonempty (f.getD 0 .none) "items" k
    let is_ ← (items (f.getD 0 .none)).mapM fun w => do
      let .node _ w _ := w | valueError "None disallowed in expression list"
      return { contextExpr := ← toExpr (w.getD 0 .none), optionalVars := ← if isNone_ (w.getD 1 .none) then pure none else some <$> toExpr (w.getD 1 .none) "Store" : WithItem }
    return (is_, ← body (f.getD 1 .none) k)
  let fors : M (Expr × Expr × List Stmt × List Stmt) := do return (← toExpr (f.getD 0 .none) "Store", ← toExpr (f.getD 1 .none), ← body (f.getD 2 .none) k, ← stmts (f.getD 3 .none))
  let tries : M (List Stmt × List ExceptHandler × List Stmt × List Stmt) := do
    let b ← body (f.getD 0 .none) k
    let none_ (i : Nat) := (items (f.getD i .none)).isEmpty
    if none_ 1 && none_ 3 then valueError s!"{k} has neither except handlers nor finalbody"
    if none_ 1 && !none_ 2 then valueError s!"{k} has orelse but no except handlers"
    let hs ← (items (f.getD 1 .none)).mapM fun h => do
      let .node _ h hp := h | valueError "None disallowed in statement list"
      let q ← sp hp
      let t ← mayExpr (h.getD 0 .none)
      return ExceptHandler.mk t (mayStr (h.getD 1 .none)) (← body (h.getD 2 .none) "ExceptHandler") q
    let fin ← stmts (f.getD 3 .none)
    return (b, hs, ← stmts (f.getD 2 .none), fin)
  let func : M FunctionDef := do
    let b ← body (f.getD 2 .none) k
    let tps ← (items (f.getD 6 .none)).mapM toTp
    let as ← toArgs (f.getD 1 .none)
    let ds ← exprs (f.getD 3 .none)
    return .mk (str1 (f.getD 0 .none)) as b ds (← mayExpr (f.getD 4 .none)) tps p
  let aliases (i : Nat) : M (List Alias) := do
    nonempty (f.getD i .none) "names" k
    (items (f.getD i .none)).mapM fun a => do
      let .node _ a ap := a | valueError "None disallowed in expression list"
      return { name := str1 (a.getD 0 .none), asName := mayStr (a.getD 1 .none), p := ⟨ap.l.toNat, ap.c.toNat, ap.el.toNat, ap.ec.toNat⟩ }
  match k with
  | "FunctionDef" => return .functionDef (← func)
  | "AsyncFunctionDef" => return .asyncFunctionDef (← func)
  | "ClassDef" =>
    let b ← body (f.getD 3 .none) k
    let tps ← (items (f.getD 5 .none)).mapM toTp
    let bs ← exprs (f.getD 1 .none)
    let ks ← (items (f.getD 2 .none)).mapM toKw
    return .classDef (.mk (str1 (f.getD 0 .none)) bs ks b (← exprs (f.getD 4 .none)) tps p)
  | "Return" => return .return_ (← mayExpr (f.getD 0 .none)) p
  | "Delete" => nonempty (f.getD 0 .none) "targets" k; return .delete (← exprs (f.getD 0 .none) "Del") p
  | "Assign" => nonempty (f.getD 0 .none) "targets" k; return .assign (← exprs (f.getD 0 .none) "Store") (← toExpr (f.getD 1 .none)) p
  | "AugAssign" => return .augAssign (← toExpr (f.getD 0 .none) "Store") (binOf (kindOf (f.getD 1 .none))) (← toExpr (f.getD 2 .none)) p
  | "AnnAssign" =>
    if kindOf (f.getD 0 .none) != "Name" && int1 (f.getD 3 .none) != 0 then typeError "AnnAssign with simple non-Name target"
    let t ← toExpr (f.getD 0 .none) "Store"
    let v ← mayExpr (f.getD 2 .none)
    return .annAssign t (← toExpr (f.getD 1 .none)) v (int1 (f.getD 3 .none) != 0) p
  | "TypeAlias" =>
    if kindOf (f.getD 0 .none) != "Name" then typeError "TypeAlias with non-Name name"
    let t ← toExpr (f.getD 0 .none) "Store"
    let ps ← (items (f.getD 1 .none)).mapM toTp
    return .typeAlias t ps (← toExpr (f.getD 2 .none)) p
  | "For" => let (a, b, c, d) ← fors; return .for_ a b c d p
  | "AsyncFor" => let (a, b, c, d) ← fors; return .asyncFor a b c d p
  | "While" => return .while_ (← toExpr (f.getD 0 .none)) (← body (f.getD 1 .none) k) (← stmts (f.getD 2 .none)) p
  | "If" => return .if_ (← toExpr (f.getD 0 .none)) (← body (f.getD 1 .none) k) (← stmts (f.getD 2 .none)) p
  | "With" => let (a, b) ← withs; return .with_ a b p
  | "AsyncWith" => let (a, b) ← withs; return .asyncWith a b p
  | "Match" =>
    let e ← toExpr (f.getD 0 .none)
    nonempty (f.getD 1 .none) "cases" k
    return .match_ e (← (items (f.getD 1 .none)).mapM fun c => do
      let .node _ c _ := c | valueError "None disallowed in statement list"
      return MatchCase.mk (← toPat (c.getD 0 .none)) (← mayExpr (c.getD 1 .none)) (← body (c.getD 2 .none) "match_case")) p
  | "Raise" =>
    if isNone_ (f.getD 0 .none) && !isNone_ (f.getD 1 .none) then valueError "Raise with cause but no exception"
    return .raise_ (← mayExpr (f.getD 0 .none)) (← mayExpr (f.getD 1 .none)) p
  | "Try" => let (a, b, c, d) ← tries; return .try_ a b c d p
  | "TryStar" => let (a, b, c, d) ← tries; return .tryStar_ a b c d p
  | "Assert" => return .assert_ (← toExpr (f.getD 0 .none)) (← mayExpr (f.getD 1 .none)) p
  | "Import" => return .import_ (← aliases 0) p
  | "ImportFrom" =>
    if int1 (f.getD 2 .none) < 0 then valueError "Negative ImportFrom level"
    return .importFrom (mayStr (f.getD 0 .none)) (← aliases 1) (int1 (f.getD 2 .none)).toNat p
  | "Global" => nonempty (f.getD 0 .none) "names" k; return .global_ ((items (f.getD 0 .none)).map str1) p
  | "Nonlocal" => nonempty (f.getD 0 .none) "names" k; return .nonlocal_ ((items (f.getD 0 .none)).map str1) p
  | "Expr" => return .expr (← toExpr (f.getD 0 .none)) p
  | "Pass" => return .pass_ p
  | "Break" => return .break_ p
  | "Continue" => return .continue_ p
  | _ => raise "SystemError" "unexpected statement"
end

/-- The tuples and frozen sets among the constants. -/
partial def given (out : Array (Constant × Value)) : Nd → M (Array (Constant × Value))
  | .node "Constant" fs _ => match fs.getD 0 .none with
    | .val v => do if v matches .tuple _ | .fset _ | .int _ | .float _ | .complex .. | .str _ | .wide _ | .bytes _ then return out.push (← constant v, v) else return out
    | _ => return out
  | .node _ xs _ | .list xs => xs.foldlM given out
  | _ => return out

/-- A `mod` object as the tree to compile, or `none` for another kind of value. -/
def fromAst (v : Value) (m : SrcMode) : M (Option ((List Stmt ⊕ Expr) × Array (Constant × Value))) := do
  if !(← isInstance v astT) then return none
  let want := match m with | .exec => "Module" | .eval => "Expression" | .single => "Interactive" | .funcType => "FunctionType"
  if !(← isInstance v (kindT want)) then typeError s!"expected {want} node, got {← typeName v}"
  let n ← ofObj "mod" v
  let .node _ f _ := n | return none
  let t ← if m == .eval then pure (.inr (← toExpr f[0]!)) else pure (.inl (← stmts f[0]!))
  return some (t, ← given #[] n)

def modNd [Start] (t : List Stmt ⊕ Expr) (m : SrcMode) : Nd :=
  match t with
    | .inr (.tuple [.tuple as _, r] _) => if m == .funcType then .node "FunctionType" #[many ex as, ex r] {} else .node "Expression" #[ex (match t with | .inr e => e | _ => r)] {}
    | .inr e => .node "Expression" #[ex e] {}
    | .inl ss => if m == .single then .node "Interactive" #[many st ss] {} else .node "Module" #[many st ss, .list #[]] {}
/-- Add the type comments. -/
partial def annotate (tab : Std.HashMap (Nat × Nat) String) : Nd → Nd
  | .node k fs p =>
    let fs := fs.map (annotate tab)
    match kinds[k]? with
    | some (kd, _) => match kd.fields.findIdx? (·.2 == "type_comment") with
      | some i => match tab[(p.l.toNat, p.c.toNat)]? with
        | some t => .node k (fs.set! i (.val (mkText t))) p
        | none => .node k fs p
      | none => .node k fs p
    | none => .node k fs p
  | .list xs => .list (xs.map (annotate tab))
  | n => n

/-- The first construct that a version of Python did not have. -/
partial def tooNew (v : Int) (up : Pos) (n : Nd) : Option (Pos × Int × String) :=
  match n with
  | .list xs => xs.findSome? (tooNew v up)
  | .node k fs p =>
    let p := if p.l == 0 then up else p
    let full (i : Nat) : Bool := match fs[i]? with | some (.list xs) => !xs.isEmpty | _ => false
    let isOne (i : Nat) : Bool := match fs[i]? with | some (.val (.int 1)) => true | _ => false
    let need : Option (Int × String) := match k with
      | "AnnAssign" => some (6, "Variable annotations syntax is")
      | "MatMult" => some (5, "The '@' operator is")
      | "AsyncFunctionDef" => some (5, "Async functions are")
      | "AsyncFor" => some (5, "Async for loops are")
      | "AsyncWith" => some (5, "Async with statements are")
      | "Await" => some (5, "Await expressions are")
      | "comprehension" => if isOne 3 then some (6, "Async comprehensions are") else none
      | "arguments" => if full 0 then some (8, "Positional-only parameters are") else none
      | "NamedExpr" => some (8, "Assignment expressions are")
      | "Match" => some (10, "Pattern matching is")
      | "TryStar" => some (11, "Exception groups are")
      | "TypeAlias" => some (12, "Type statement is")
      | "FunctionDef" => if full 6 then some (12, "Type parameter lists are") else none
      | "ClassDef" => if full 5 then some (12, "Type parameter lists are") else none
      | _ => none
    match need with
    | some (w, msg) => if v < w then some (p, w, msg) else fs.findSome? (tooNew v p)
    | none => fs.findSome? (tooNew v p)
  | _ => none

def toAst (t : List Stmt ⊕ Expr) (m : SrcMode) : M Value := do
  let notes ← notes.get
  let _ : Start := ⟨max (← cDepth.get) (cLimit - min cLimit (← stackRoom 256))⟩
  let mut n := modNd t m
  if notes.version < 12 then
    let bad (l c el ec : Int) (msg : String) : M Unit := Syn.raiseAt msg (l.toNat, c + 1, el.toNat, ec + 1) .none "<unknown>"
    if let some p := notes.underscore then
      bad p.l p.c p.el p.ec "Underscores in numeric literals are only supported in Python 3.6 and greater"
    if let some (p, w, msg) := tooNew notes.version {} n then bad p.l p.c p.el p.ec s!"{msg} only supported in Python 3.{w} and greater"
  if !notes.types.isEmpty then n := annotate (notes.types.foldl (fun m (k, v) => m.insert k v) {}) n
  if let .node "Module" #[b, _] p := n then
    if !notes.ignores.isEmpty then
      n := .node "Module" #[b, .list (notes.ignores.map fun (l, t) => .node "TypeIgnore" #[.val (.int l), .val (mkText t)] {})] p
  toObj n Start.d

/-- Put the very objects of a program back among the constants. -/
partial def keep (own : Array (Constant × Value)) (n : Nd) : Nd :=
  if own.isEmpty then n else match n with
  | .node "Constant" fs p =>
    let c := match fs.getD 0 .none with | .val v => known v | .coll .. => coll? (fs.getD 0 .none) | _ => none
    match c.bind fun c => own.find? (·.1.same c) with
    | some (_, v) => .node "Constant" (fs.set! 0 (.val v)) p
    | none => n
  | .node k fs p => .node k (fs.map (keep own)) p
  | .list xs => .list (xs.map (keep own))
  | n => n
where
  known (v : Value) : Option Constant := if v matches .tuple _ then Bytecode.Fold.ofValue v else none
  coll? : Nd → Option Constant
    | .val v => Bytecode.Fold.ofValue v
    | .coll set xs => (xs.toList.mapM coll?).map fun cs => if set then .frozenset cs else .tuple cs
    | _ => none

/-- A tree as tuples: `None`, `(value,)`, `(items, None)` or `(kind, fields, line, column, end line, end column)`. -/
partial def pack : Nd → Value
  | .none => .none
  | .val v => .tuple #[v]
  | .list xs => .tuple #[.tuple (xs.map pack), .none]
  | .coll set xs => .tuple #[.tuple (xs.map pack), .bool set]
  | .node k fs p => .tuple #[mkText k, .tuple (fs.map pack), .int p.l, .int p.c, .int p.el, .int p.ec]
partial def unpack : Value → M Nd
  | .none => return .none
  | .tuple #[v] => return .val v
  | .tuple #[.tuple xs, .none] => return .list (← xs.mapM unpack)
  | .tuple #[.tuple xs, .bool set] => do return .val (← toObj (.coll set (← xs.mapM unpack)))
  | .tuple #[.str k, .tuple fs, .int l, .int c, .int el, .int ec] => return .node k (← fs.mapM unpack) ⟨l, c, el, ec⟩  -- one form: names of nodes
  | _ => valueError "bad marshal data (syntax tree)"

def initAst : BaseIO Unit := do
  astHook.set toAst
  unAstHook.set fromAst
  packTree.set fun t m own => return pack (keep own (let _ : Start := ⟨0⟩; modNd t m))
  unpackTree.set fun v m => do
    let n ← unpack v
    let .node _ f _ := n | return none
    let t ← if m == .eval then pure (.inr (← toExpr f[0]!)) else pure (.inl (← stmts f[0]!))
    return some (t, ← given #[] n)
  let strs (l : Array String) : Value := .tuple (l.map mkText)
  regV astT "_fields" (.tuple #[])
  regV astT "_attributes" (.tuple #[])
  regV astT "__match_args__" (.tuple #[])
  for (_, k, c) in kinds.toList do
    openCls c
    let fs := strs (k.fields.map (·.2))
    regV c "_fields" fs
    regV c "__match_args__" fs
    if k.sum == "AST" then regV c "_attributes" (if k.located then strs #["lineno", "col_offset", "end_lineno", "end_col_offset"] else .tuple #[])
    for (t, n) in k.fields do if t.endsWith "?" then regV c n .none
    if k.sum == "AST" && k.located && !["pattern", "type_param"].contains k.name then
      regV c "end_lineno" .none
      regV c "end_col_offset" .none
  openCls astT
  regGet astT "__dict__" instDict (some setOwnDict)
  regStatic astT "__new__" fun a _ => newObj a[0]! .none
  reg astT "__init__" fun a kws => do
    let self := a[0]!
    let fv ← getattr (typeOf self) "_fields"
    let fs ← toArr fv
    let n := a.size - 1
    if n > fs.size then typeError s!"{← shortName self} constructor takes at most {fs.size} positional argument{if fs.size == 1 then "" else "s"}"
    let mut names := #[]
    for f in fs do names := names.push (← strV f)
    for i in [0:n] do setattr self names[i]! a[i + 1]!
    for (k, v) in kws do
      if let some i := names.idxOf? k then if i < n then typeError s!"{← shortName self} got multiple values for argument '{k}'"
      setattr self k v
    return .none
  reg astT "__reduce__" fun a _ => do
    match ← tryAttr a[0]! "__dict__" with
    | some d => return .tuple #[typeOf a[0]!, .tuple #[], d]
    | none => return .tuple #[typeOf a[0]!, .tuple #[]]
  defMod "_ast" do
    return [("AST", astT), ("PyCF_ONLY_AST", .int 0x400), ("PyCF_TYPE_COMMENTS", .int 0x1000), ("PyCF_ALLOW_TOP_LEVEL_AWAIT", .int 0x2000)]
      ++ kinds.toList.map fun (n, _, c) => (n, c)

initialize initAst

end LeanPython.VM.AstMod
