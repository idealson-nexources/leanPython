/- Constant folding on the syntax tree: a port of CPython 3.12's `ast_opt.c`. -/
import LeanPython.VM.Compile
set_option autoImplicit false

namespace LeanPython.VM.Bytecode.Fold
open Syn

structure Env where
  optimize : Nat
  /-- `from __future__ import annotations` -/
  annotations : Bool
  /-- Next number of a node opening a scope. -/
  uid : Cell Nat

abbrev FM := ReaderT Env BaseIO

/-- Lines above this carry the number of a node that opens a scope, which links it to its symbol table. -/
def tagBase : Nat := 0x100000000
def tag (p : Sp) : FM Sp := do
  let n ← (← read).uid.modifyGet fun n => (n, n + 1)
  return { p with l := p.l + n * tagBase }

partial def ofValue : Value → Option Constant
  | .none => some .none_
  | .bool b => some (if b then .true_ else .false_)
  | .ellipsis => some .ellipsis
  | .int n => some (.int n)
  | .float f => some (.float_ f)
  | .complex a b => some (.complex a b)
  | .str s | .wide s => some (.string s)
  | .bytes b => some (.bytes b)
  | .tuple xs => (xs.toList.mapM ofValue).map .tuple
  | _ => none

def isFrozen : Constant → Bool | .frozenset _ => true | _ => false

/-- Number of items left out of `limit`, or none when there are more. -/
partial def complexity (c : Constant) (limit : Int) : Int :=
  match c with
  | .tuple cs | .frozenset cs => cs.foldl (fun l x => if l < 0 then l else complexity x l) (limit - cs.length)
  | _ => limit

def bits (n : Int) : Nat := if n == 0 then 0 else n.natAbs.log2 + 1

def run (p : Sp) (e : Expr) (x : M Value) : FM Expr := do
  match ← x.toBaseIO with
  | .ok v => return match ofValue v with | some c => .constant c p | none => e
  | .error _ => return e

partial def mulOk (a b : Constant) : Bool :=
  let int? : Constant → Option Int | .int n => some n | .true_ => some 1 | .false_ => some 0 | _ => none
  match int? a, int? b with
  | some x, some y => x == 0 || y == 0 || bits x + bits y ≤ 128
  | some n, none =>
    let small := n ≥ 0 && n < 0x8000000000000000
    match b with
    | .tuple cs | .frozenset cs => cs.isEmpty || (small && n ≤ 256 / cs.length && (n == 0 || complexity b (1024 / n) ≥ 0))
    | .string s _ => s.isEmpty || (small && n ≤ 4096 / s.length)
    | .bytes s => s.size == 0 || (small && n ≤ 4096 / s.size)
    | _ => true
  | none, some _ => match b, a with
    | _, .tuple _ | _, .frozenset _ | _, .string .. | _, .bytes _ => mulOk b a
    | _, _ => true
  | none, none => true

def starred (es : List Expr) : Bool := es.any fun e => e matches .starred ..

/-- `'…%s…' % (…)` as an f-string, where the format is simple enough. -/
def format (s : String) (es : List Expr) (p : Sp) : Option Expr := Id.run do
  let cs := s.toList.toArray
  let n := cs.size
  let mut out := #[]
  let mut pos := 0
  let mut rest := es
  repeat
    let mut lit := ""
    while pos < n do
      if cs[pos]! != '%' then
        lit := lit.push cs[pos]!
        pos := pos + 1
      else if pos + 1 < n && cs[pos + 1]! == '%' then
        lit := lit.push '%'
        pos := pos + 2
      else break
    if !lit.isEmpty then out := out.push (.constant (.string lit) {})
    if pos ≥ n then break
    let e :: r := rest | return none
    rest := r
    pos := pos + 1
    let mut left := false
    while pos < n && "-+ #0".contains cs[pos]! do
      if cs[pos]! == '-' then left := true
      pos := pos + 1
    let mut width : Option Nat := none
    let mut prec : Option Nat := none
    let mut digits := 0
    while pos < n && cs[pos]!.isDigit do
      width := some (width.getD 0 * 10 + (cs[pos]!.toNat - 48))
      pos := pos + 1
      digits := digits + 1
      if digits ≥ 3 then return none
    if pos < n && cs[pos]! == '.' then
      pos := pos + 1
      prec := some 0
      digits := 0
      while pos < n && cs[pos]!.isDigit do
        prec := some (prec.getD 0 * 10 + (cs[pos]!.toNat - 48))
        pos := pos + 1
        digits := digits + 1
        if digits ≥ 3 then return none
    if pos ≥ n then return none
    let c := cs[pos]!
    pos := pos + 1
    if c != 's' && c != 'r' && c != 'a' then return none
    let spec := (if !left && width.any (· > 0) then ">" else "") ++ (match width with | some w => toString w | none => "") ++
      (match prec with | some w => "." ++ toString w | none => "")
    out := out.push (.formattedValue e (some c) (if spec.isEmpty then none else some (.constant (.string spec) {})) e.p)
  if !rest.isEmpty then return none
  return some (.fstring out.toList p)

def constants (es : List Expr) : Option (List Constant) := es.mapM fun e => match e with | .constant c _ => some c | _ => none

def key (c : Constant) : Value := match c with | .frozenset cs => .tuple (cs.map Compile.constV).toArray | c => Compile.constV c

/-- Literal lists and sets that are only iterated over or searched. -/
def iter (e : Expr) : FM Expr := do
  match e with
  | .list_ es p =>
    if starred es then return e
    match constants es with
    | some cs => return .constant (.tuple cs) p
    | none => return .tuple es p
  | .set_ es p =>
    match constants es with
    | some cs =>
      -- equal items count once
      let mut seen := PSet.empty
      let mut out := #[]
      for c in cs do
        let v := key c
        let old := seen
        match ← (do if ← setHas old v then return none else return some (← setAdd old v) : M (Option PSet)).toBaseIO with
        | .ok (some s) =>
          seen := s
          out := out.push c
        | .ok none => pure ()
        | .error _ => return e
      return .constant (.frozenset out.toList) p
    | none => return e
  | e => return e

/-- Is the first statement a docstring? -/
def hasDoc : List Stmt → Bool
  | .expr (.constant (.string ..) _) _ :: _ => true
  | _ => false

mutual
partial def expr (e : Expr) (load : Bool := true) : FM Expr := do
  match e with
  | .name n p => if load && n == "__debug__" then return .constant (if (← read).optimize == 0 then .true_ else .false_) p else return e
  | .constant .. => return e
  | .boolOp op es p => return .boolOp op (← es.mapM expr) p
  | .binOp a op b p =>
    let a ← expr a
    let b ← expr b
    let e := Expr.binOp a op b p
    let .constant x _ := a | return e
    if op matches .mod then
      if let .string s _ := x then
        if let .tuple es _ := b then
          if !starred es then return (format s es p).getD e
    let .constant y _ := b | return e
    if isFrozen x || isFrozen y then return e
    let ok := match op, x, y with
      | .mod, .string .., _ | .mod, .bytes _, _ => false
      | .mult, x, y => mulOk x y
      | .pow, .int m, .int n => m == 0 || n ≤ 0 || bits m ≤ 128 / n
      | .lShift, .int m, .int n => m == 0 || n == 0 || (n > 0 && n ≤ 128 && bits m + n.toNat ≤ 128)
      | _, _, _ => true
    if !ok then return e
    run p e (binop op (Compile.constV x) (Compile.constV y))
  | .unaryOp op a p =>
    let a ← expr a
    let e := Expr.unaryOp op a p
    match op, a with
    -- CPython keeps the location of the comparison
    | .not_, .compare x [(c, y)] p =>
      match (match c with | .is_ => some .isNot | .isNot => some .is_ | .in_ => some .notIn | .notIn => some .in_ | _ => none : Option CmpOp) with
      | some c => return .compare x [(c, y)] p
      | none => return e
    | .not_, .constant (.frozenset cs) _ => return .constant (if cs.isEmpty then .true_ else .false_) p
    | .not_, .constant c _ => run p e (return .bool !(← truthy (Compile.constV c)))
    | .invert, .constant .true_ _ => return .constant (.int (-2)) p
    | .invert, .constant .false_ _ => return .constant (.int (-1)) p
    | _, .constant c _ => if isFrozen c then return e else run p e (unop op (Compile.constV c))
    | _, _ => return e
  | .lambda_ a b p => return .lambda_ (← arguments a) (← expr b) (← tag p)
  | .ifExp c a b p => return .ifExp (← expr c) (← expr a) (← expr b) p
  | .dict ps p => return .dict (← ps.mapM fun (k, v) => return (← k.mapM expr, ← expr v)) p
  | .set_ es p => return .set_ (← es.mapM expr) p
  | .listComp x gs p => return .listComp (← expr x) (← gs.mapM gen) (← tag p)
  | .setComp x gs p => return .setComp (← expr x) (← gs.mapM gen) (← tag p)
  | .dictComp k v gs p => return .dictComp (← expr k) (← expr v) (← gs.mapM gen) (← tag p)
  | .generatorExp x gs p => return .generatorExp (← expr x) (← gs.mapM gen) (← tag p)
  | .await_ x p => return .await_ (← expr x) p
  | .yield_ x p => return .yield_ (← x.mapM expr) p
  | .yieldFrom x p => return .yieldFrom (← expr x) p
  | .compare a r p =>
    let a ← expr a
    let r ← r.mapM fun (c, x) => return (c, ← expr x)
    match r.reverse with
    | (c, x) :: rest => if c matches .in_ | .notIn then return .compare a ((c, ← iter x) :: rest).reverse p else return .compare a r p
    | [] => return .compare a r p
  | .call f as_ ks p => return .call (← expr f) (← as_.mapM expr) (← ks.mapM kw) p
  | .formattedValue x c s p => return .formattedValue (← expr x) c (← s.mapM expr) p
  | .fstring es p => return .fstring (← es.mapM expr) p
  | .attribute o n p => return .attribute (← expr o) n p
  | .subscript o i p =>
    let o ← expr o
    let i ← expr i
    let e := Expr.subscript o i p
    if !load then return e
    match o, i with
    | .constant x _, .constant y _ => if isFrozen x || isFrozen y then return e else run p e (getitem (Compile.constV x) (Compile.constV y))
    | _, _ => return e
  | .starred x p => return .starred (← expr x load) p
  | .slice a b c p => return .slice (← a.mapM expr) (← b.mapM expr) (← c.mapM expr) p
  | .list_ es p => return .list_ (← es.mapM (expr · load)) p
  | .tuple es p =>
    let es ← es.mapM (expr · load)
    if load then if let some cs := constants es then return .constant (.tuple cs) p
    return .tuple es p
  | .namedExpr t v p => return .namedExpr t (← expr v) p
partial def kw : CallKeyword → FM CallKeyword
  | .mk n v p => return .mk n (← expr v) p
partial def gen : Comprehension → FM Comprehension
  | .mk t i ifs a => do
    let t ← expr t false
    let i ← expr i
    let ifs ← ifs.mapM expr
    return .mk t (← iter i) ifs a
partial def arg : Arg → FM Arg
  | .mk n a p => return .mk n (← ann a) p
partial def ann (a : Option Expr) : FM (Option Expr) := do if (← read).annotations then return a else a.mapM expr
partial def arguments : Arguments → FM Arguments
  | .mk po as_ va ko kd ka ds => return .mk (← po.mapM arg) (← as_.mapM arg) (← va.mapM arg) (← ko.mapM arg) (← kd.mapM (·.mapM expr)) (← ka.mapM arg) (← ds.mapM expr)
end

partial def pattern (q : MatchPattern) : FM MatchPattern := do
  match q with
  | .matchValue e p => return .matchValue (← expr e) p
  | .matchClass c ps ns ks p => return .matchClass (← expr c) (← ps.mapM pattern) ns (← ks.mapM pattern) p
  | .matchSequence ps p => return .matchSequence (← ps.mapM pattern) p
  | .matchMapping ks ps r p => return .matchMapping (← ks.mapM expr) (← ps.mapM pattern) r p
  | .matchAs q n p => return .matchAs (← q.mapM pattern) n p
  | .matchOr ps p => return .matchOr (← ps.mapM pattern) p
  | q => return q

mutual
partial def body (ss : List Stmt) : FM (List Stmt) := do
  let doc := hasDoc ss
  let ss ← ss.mapM stmt
  match ss with
  | .expr e p :: r => if !doc && hasDoc ss then return .expr (.fstring [e] p) p :: r else return ss
  | _ => return ss
partial def tparam (t : TypeParam) : FM TypeParam := return { t with bound := ← t.bound.mapM expr, p := ← tag t.p }
partial def handler : ExceptHandler → FM ExceptHandler
  | .mk t n b p => return .mk (← t.mapM expr) n (← b.mapM stmt) p
partial def item (i : WithItem) : FM WithItem := return { contextExpr := ← expr i.contextExpr, optionalVars := ← i.optionalVars.mapM (expr · false) }
partial def func : FunctionDef → FM FunctionDef
  | .mk n a b ds r tps p => return .mk n (← arguments a) (← body b) (← ds.mapM expr) (← ann r) (← tps.mapM tparam) (← tag p)
partial def stmt (s : Stmt) : FM Stmt := do
  match s with
  | .functionDef f => return .functionDef (← func f)
  | .asyncFunctionDef f => return .asyncFunctionDef (← func f)
  | .classDef (.mk n bs ks b ds tps p) => return .classDef (.mk n (← bs.mapM expr) (← ks.mapM kw) (← body b) (← ds.mapM expr) (← tps.mapM tparam) (← tag p))
  | .return_ v p => return .return_ (← v.mapM expr) p
  | .delete ts p => return .delete (← ts.mapM (expr · false)) p
  | .assign ts v p => return .assign (← ts.mapM (expr · false)) (← expr v) p
  | .augAssign t op v p => return .augAssign (← expr t false) op (← expr v) p
  | .annAssign t a v s p => return .annAssign (← expr t false) ((← ann (some a)).getD a) (← v.mapM expr) s p
  | .typeAlias n tps v p => return .typeAlias n (← tps.mapM tparam) (← expr v) (← tag p)
  | .for_ t i b e p =>
    let t ← expr t false
    let i ← expr i
    return .for_ t (← iter i) (← b.mapM stmt) (← e.mapM stmt) p
  | .asyncFor t i b e p => return .asyncFor (← expr t false) (← expr i) (← b.mapM stmt) (← e.mapM stmt) p
  | .while_ c b e p => return .while_ (← expr c) (← b.mapM stmt) (← e.mapM stmt) p
  | .if_ c b e p => return .if_ (← expr c) (← b.mapM stmt) (← e.mapM stmt) p
  | .with_ is_ b p => return .with_ (← is_.mapM item) (← b.mapM stmt) p
  | .asyncWith is_ b p => return .asyncWith (← is_.mapM item) (← b.mapM stmt) p
  | .raise_ a b p => return .raise_ (← a.mapM expr) (← b.mapM expr) p
  | .try_ b hs e f p => return .try_ (← b.mapM stmt) (← hs.mapM handler) (← e.mapM stmt) (← f.mapM stmt) p
  | .tryStar_ b hs e f p => return .tryStar_ (← b.mapM stmt) (← hs.mapM handler) (← e.mapM stmt) (← f.mapM stmt) p
  | .assert_ a b p => return .assert_ (← expr a) (← b.mapM expr) p
  | .expr e p => return .expr (← expr e) p
  | .match_ e cs p => return .match_ (← expr e) (← cs.mapM fun (.mk q g b) => return .mk (← pattern q) (← g.mapM expr) (← b.mapM stmt)) p
  | s => return s
end

end LeanPython.VM.Bytecode.Fold
