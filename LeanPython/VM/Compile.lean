/- AST → IR: name resolution, and rewriting of `yield`/`await` into statements so that a
suspended frame is described by a stack of blocks (see `K`). -/
import LeanPython.VM.Code
import Std.Data.HashMap
import Std.Data.HashSet
set_option autoImplicit false

namespace LeanPython.VM.Compile
open LeanPython.AST
open LeanPython.Lexer (SourceSpan)
open Std (HashMap HashSet)

inductive ScopeKind where | module | cls | func
  deriving BEq, Inhabited

structure Scope where
  kind : ScopeKind
  names : HashMap String Nat := {}
  /-- Comprehension variables, innermost first. -/
  overlays : List (HashMap String Nat) := []
  slotNames : Array String := #[]
  cells : Array Nat := #[]
  caps : Array (Nat × Nat) := #[]
  /-- Class scopes: enclosing-function variables read from the body. -/
  capd : HashMap String Nat := {}
  globals : HashSet String := {}
  isGenexp : Bool := false
  qual : String := ""
  deriving Inhabited

structure St where
  scopes : List Scope := []
  out : Array S := #[]
  lines : Array Nat := #[]
  susp : Bool := false
  line : Nat := 0
  file : String := ""
  /-- Enclosing class name, for `__private` mangling. -/
  cls : Option String := none
  tmp : Nat := 0

abbrev CM := StateT St (Except String)

/-- Compile errors carry their line after a NUL. -/
def err {α : Type} (m : String) : CM α := do throw s!"{m}\x00{(← get).line}"

def scope : CM Scope := return (← get).scopes.head!
def modScopeAt (i : Nat) (f : Scope → Scope) : CM Unit :=
  modify fun s => { s with scopes := s.scopes.modify i f }
def modScope (f : Scope → Scope) : CM Unit := modScopeAt 0 f

def newSlotAt (i : Nat) (name : String) : CM Nat := do
  let sc := (← get).scopes[i]!
  let n := sc.slotNames.size
  modScopeAt i fun s => { s with slotNames := s.slotNames.push name }
  return n

def addCell (i slot : Nat) : CM Unit := modScopeAt i fun s =>
  if s.cells.contains slot || s.caps.any (·.2 == slot) then s else { s with cells := s.cells.push slot }

def mangle (n : String) : CM String := do
  match (← get).cls with
  | some c =>
    if n.startsWith "__" && !n.endsWith "__" && !n.contains '.' then
      return "_" ++ (c.dropWhile (· == '_')).toString ++ n
    else return n
  | none => return n

/-- Make variable `n` of an enclosing function available in scope `i`; its slot there. -/
partial def capture (i : Nat) (n : String) : CM (Option Nat) := do
  let some p := (← get).scopes[i + 1]? | return none
  let own := (p.overlays.findSome? (·[n]?)).orElse fun _ =>
    if p.kind == .func || n == "__class__" then p.names[n]? else none
  let src ← match own with
    | some s => addCell (i + 1) s; pure (some s)
    | none =>
      if p.globals.contains n then pure none else
      match (if p.kind == .func then none else p.capd[n]?) with
      | some s => pure (some s)
      | none => capture (i + 1) n
  let some src := src | return none
  let s ← newSlotAt i n
  modScopeAt i fun sc =>
    let sc := { sc with caps := sc.caps.push (src, s) }
    if sc.kind == .func then { sc with names := sc.names.insert n s } else { sc with capd := sc.capd.insert n s }
  return some s

def loadName (n : String) : CM E := do
  let n ← mangle n
  let sc ← scope
  if let some s := sc.overlays.findSome? (·[n]?) then return .loc s n
  if sc.globals.contains n then return .glob n
  match sc.kind with
  | .func =>
    if let some s := sc.names[n]? then return .loc s n
    match ← capture 0 n with
    | some s => return .loc s n
    | none => return .glob n
  | .cls =>
    let slot ← match sc.capd[n]? with
      | some s => pure (some s)
      | none => capture 0 n
    return .name n slot
  | .module => return .glob n

def storeName (n : String) : CM T := do
  let n ← mangle n
  let sc ← scope
  if sc.globals.contains n then return .glob n
  match sc.kind with
  | .func => match sc.names[n]? with
    | some s => return .loc s
    | none =>
      let s ← newSlotAt 0 n
      modScope fun sc => { sc with names := sc.names.insert n s }
      return .loc s
  | .cls => return .name n
  | .module => return .glob n

/-- `:=` binds in the function containing any comprehension. -/
partial def storeWalrus (n : String) : CM T := do
  let sc ← scope
  if !sc.isGenexp then return ← storeName n
  let rec go (i : Nat) : CM Bool := do
    let some sc := (← get).scopes[i]? | return false
    if sc.isGenexp then go (i + 1)
    else if sc.kind != .func || sc.globals.contains n then return false
    else
      if !sc.names.contains n then
        let s ← newSlotAt i n
        modScopeAt i fun sc => { sc with names := sc.names.insert n s }
      return true
  if ← go 1 then
    match (← scope).names[n]? with
    | some s => return .loc s
    | none => return .loc ((← capture 0 n).getD 0)
  else return .glob n

-- ============================================================
-- Names bound by a function body
-- ============================================================

partial def targetNames : Expr → List String
  | .name n _ => [n]
  | .tuple es _ | .list_ es _ => es.flatMap targetNames
  | .starred e _ => targetNames e
  | _ => []

partial def patNames : MatchPattern → List String
  | .matchCapture n p => n :: (p.map patNames).getD []
  | .matchClass _ a _ b => (a ++ b).flatMap patNames
  | .matchOr ps | .matchSequence ps => ps.flatMap patNames
  | .matchStar n => n.toList
  | .matchMapping _ ps r => ps.flatMap patNames ++ r.toList
  | _ => []

structure Bound where
  names : List String := []
  globals : List String := []
  nonlocals : List String := []

partial def bound (b : Bound) (ss : List Stmt) : Bound := ss.foldl one b
where
  add (b : Bound) (ns : List String) : Bound := { b with names := ns ++ b.names }
  root (n : String) : String := (n.splitOn ".").head!
  one (b : Bound) : Stmt → Bound
    | .assign ts _ _ => add b (ts.flatMap targetNames)
    | .augAssign t _ _ _ | .annAssign t _ _ _ _ => add b (targetNames t)
    | .delete ts _ => add b (ts.flatMap targetNames)
    | .import_ as_ _ => add b (as_.map fun a => a.asName.getD (root a.name))
    | .importFrom _ as_ _ _ => add b (as_.map fun a => a.asName.getD a.name)
    | .if_ _ x y _ | .while_ _ x y _ => bound (bound b x) y
    | .for_ t _ x y _ | .asyncFor t _ x y _ => bound (bound (add b (targetNames t)) x) y
    | .with_ is_ x _ | .asyncWith is_ x _ =>
      bound (add b (is_.flatMap fun i => (i.optionalVars.map targetNames).getD [])) x
    | .try_ x hs y z _ | .tryStar_ x hs y z _ =>
      let b := hs.foldl (fun b h => bound (add b h.name.toList) h.body) (bound b x)
      bound (bound b y) z
    | .functionDef f | .asyncFunctionDef f => add b [f.name]
    | .classDef c => add b [c.name]
    | .global_ ns _ => { b with globals := ns ++ b.globals }
    | .nonlocal_ ns _ => { b with nonlocals := ns ++ b.nonlocals }
    | .match_ _ cs _ => cs.foldl (fun b c => bound (add b (patNames c.pattern)) c.body) b
    | .typeAlias n _ _ => add b [n]
    | _ => b

-- ============================================================
-- Source text of annotations (for forward references)
-- ============================================================

partial def exprText : Expr → String
  | .name n _ => n
  | .attribute e n _ => exprText e ++ "." ++ n
  | .subscript e (.tuple es _) _ => s!"{exprText e}[{", ".intercalate (es.map exprText)}]"
  | .subscript e i _ => s!"{exprText e}[{exprText i}]"
  | .binOp a _ b _ => s!"{exprText a} | {exprText b}"
  | .constant (.string s) _ => s
  | .constant .none_ _ => "None"
  | .constant (.int n) _ => toString n
  | .list_ es _ => s!"[{", ".intercalate (es.map exprText)}]"
  | _ => "..."

-- ============================================================
-- Emission
-- ============================================================

def emit (s : S) (susp : Bool := false) : CM Unit :=
  modify fun st => { st with out := st.out.push s, lines := st.lines.push st.line, susp := st.susp || susp }

/-- Collect the statements emitted by `x` into a block. -/
def block (x : CM Unit) : CM Block := do
  let st ← get
  set { st with out := #[], lines := #[], susp := false }
  x
  let st' ← get
  set { st' with out := st.out, lines := st.lines, susp := st.susp }
  return .mk st'.out st'.lines st'.susp

def sp0 : SourceSpan := default
def nm (n : String) : Expr := .name n sp0

def freshTmp : CM String := do
  let n := (← get).tmp
  modify fun s => { s with tmp := n + 1 }
  let name := s!"${n}"
  let s ← newSlotAt 0 name
  modScope fun sc => { sc with names := sc.names.insert name s }
  return name

/-- Temporaries live in slots whatever the scope kind. -/
def tmpT (n : String) : CM T := return .loc ((← scope).names[n]?.getD 0)

def susp (e : Expr) : Bool := exprContainsYield true e

def constV : Constant → Value
  | .none_ => .none
  | .true_ => .bool true
  | .false_ => .bool false
  | .ellipsis => .ellipsis
  | .int n => .int n
  | .float_ f => .float f
  | .imaginary f => .complex 0 f
  | .string s => .str s
  | .bytes b => .bytes b

def pushOverlay (ns : List String) : CM (Array Nat) := do
  let mut m : HashMap String Nat := {}
  let mut slots := #[]
  for n in ns do
    if !m.contains n then
      let s ← newSlotAt 0 n
      m := m.insert n s
      slots := slots.push s
  modScope fun sc => { sc with overlays := m :: sc.overlays }
  return slots
def popOverlay : CM Unit := modScope fun sc => { sc with overlays := sc.overlays.tail }

def argNames (a : Arguments) : List String :=
  ((a.posOnlyArgs ++ a.args ++ a.kwOnlyArgs).map (·.name)) ++ (a.varArg.map (·.name)).toList ++ (a.kwArg.map (·.name)).toList

mutual

partial def expr (e : Expr) : CM E := do
  match e with
  | .name n _ => if n.startsWith "$" then return .loc ((← scope).names[n]?.getD 0) n else loadName n
  | .constant c _ => return .const (constV c)
  | .binOp a op b _ => return .bin op (← expr a) (← expr b)
  | .unaryOp op a _ => do
    match op, ← expr a with
    | .uSub, .const (.int n) => return .const (.int (-n))
    | .uSub, .const (.float f) => return .const (.float (-f))
    | op, a => return .un op a
  | .boolOp op es _ => do
    let es ← es.mapM expr
    let f := match op with | .and_ => E.and_ | .or_ => E.or_
    match es.reverse with
    | [] => return default
    | l :: r => return r.foldl (fun acc x => f x acc) l
  | .compare a cs _ => return .cmp (← expr a) (← cs.toArray.mapM fun (o, x) => return (o, ← expr x))
  | .call f args kws _ => do
    if let .name "super" _ := f then
      if args.isEmpty && kws.isEmpty && (← scope).kind == .func then
        if let .loc c _ ← loadName "__class__" then return .super0 c 0
    let as ← args.toArray.mapM expr
    let star := args.any fun a => match a with | .starred .. => true | _ => false
    if kws.isEmpty && !star then
      match f with
      | .attribute o n _ => return .meth (← expr o) (← mangle n) as
      | _ => return .call (← expr f) as
    let kw ← kws.toArray.mapM fun k => return (k.name, ← expr k.value)
    return .callX (← expr f) as kw
  | .attribute o n _ => return .attr (← expr o) (← mangle n)
  | .subscript o i _ => return .sub (← expr o) (← expr i)
  | .starred e _ => return .star (← expr e)
  | .ifExp c a b _ => return .ite (← expr c) (← expr a) (← expr b)
  | .lambda_ ps b sp =>
    func "<lambda>" ps [.return_ (some b) sp] none false sp
  | .listComp x gs _ => comp 0 gs x none
  | .setComp x gs _ => comp 1 gs x none
  | .dictComp k v gs _ => comp 2 gs k (some v)
  | .generatorExp x gs sp => genexp x gs sp
  | .fstring ps _ => return .fstr (← ps.toArray.mapM expr)
  | .formattedValue e c s _ => return .fmt (← expr e) c (← s.mapM expr)
  | .namedExpr t v _ => do
    let v ← expr v
    match t with
    | .name n _ => return .walrus (← storeWalrus n) v
    | _ => err "SyntaxError: cannot use assignment expressions with this target"
  | .slice a b c _ => do
    let f (x : Option Expr) : CM E := match x with | some x => expr x | none => return .const .none
    return .slice (← f a) (← f b) (← f c)
  | .tuple es _ => do
    let es ← es.toArray.mapM expr
    let cs := es.filterMap fun e => match e with | .const v => some v | _ => none
    if cs.size == es.size then return .const (.tuple cs)
    return .tuple es
  | .list_ es _ => return .list (← es.toArray.mapM expr)
  | .set_ es _ => return .set (← es.toArray.mapM expr)
  | .dict ps _ => return .dict (← ps.toArray.mapM fun (k, v) => return (← k.mapM expr, ← expr v))
  | .await_ .. => err "SyntaxError: 'await' outside async function"
  | .yield_ .. | .yieldFrom .. => err "SyntaxError: 'yield' outside function"

/-- Comprehensions run inline, with their variables in fresh slots (as in PEP 709). -/
partial def comp (kind : Nat) (gs : List Comprehension) (x : Expr) (v : Option Expr) : CM E := do
  let first ← match gs with
    | g :: _ => expr g.iter
    | [] => err "empty comprehension"
  let fresh ← pushOverlay (gs.flatMap fun g => targetNames g.target)
  let mut out := #[]
  for g in gs do
    let it ← if out.isEmpty then pure first else expr g.iter
    let t ← target g.target true
    out := out.push (G.mk t it (← g.ifs.toArray.mapM expr))
  let x ← expr x
  let v ← match v with
    | some v => expr v
    | none => pure default
  popOverlay
  return .comp kind fresh out x v

partial def genexp (x : Expr) (gs : List Comprehension) (sp : SourceSpan) : CM E := do
  match gs with
  | [] => err "empty comprehension"
  | g :: rest =>
    let inner := (gs.reverse.foldl (fun (body : List Stmt) (h : Comprehension) =>
      let body := h.ifs.reverse.foldl (fun b c => [Stmt.if_ c b [] sp]) body
      [if h.isAsync then .asyncFor h.target h.iter body [] sp else .for_ h.target h.iter body [] sp])
      [.expr (.yield_ (some x) sp) sp])
    let isAsync := gs.any (·.isAsync) || exprContainsYield true x || rest.any (compContainsYield true)
      || g.ifs.any (exprContainsYield true)
    let inner := match inner with
      | [.for_ t _ b e s] => [.for_ t (nm ".0") b e s]
      | [.asyncFor t _ b e s] => [.asyncFor t (nm ".0") b e s]
      | s => s
    let it ← expr g.iter
    let f ← func "<genexpr>" (.mk [] [.mk ".0" none sp] none [] [] none []) inner none isAsync sp (isGenexp := true)
    return .call f #[it]

/-- Compile a function to the expression creating it. -/
partial def func (name : String) (ps : Arguments) (body : List Stmt) (returns : Option Expr) (isAsync : Bool)
    (sp : SourceSpan) (isGenexp : Bool := false) : CM E := do
  let dflts ← ps.defaults.toArray.mapM expr
  let kwDflts ← ps.kwDefaults.toArray.mapM fun d => d.mapM expr
  let outer ← scope
  let qual := outer.qual ++ name
  let anns := (ps.posOnlyArgs ++ ps.args ++ ps.varArg.toList ++ ps.kwOnlyArgs ++ ps.kwArg.toList).filterMap
    fun a => a.annotation.map fun x => (a.name, x)
  let anns := anns ++ (returns.map fun r => ("return", r)).toList
  let ann ← if anns.isEmpty then pure none else some <$> annCode anns
  let params ← (argNames ps).mapM mangle
  let b := bound {} body
  let nonlocals ← b.nonlocals.mapM mangle
  let globals ← b.globals.mapM mangle
  let locals ← b.names.reverse.mapM mangle
  let mut names : HashMap String Nat := {}
  let mut slots := #[]
  for n in params ++ locals do
    if !names.contains n && !(globals.contains n) && !(nonlocals.contains n) then
      names := names.insert n slots.size
      slots := slots.push n
  let hasY := stmtsContainYield false body
  let kind := if isAsync then (if hasY then .agen else .coro) else if hasY then CodeKind.gen else .plain
  let saved ← get
  modify fun s => { s with scopes := { kind := .func, names, slotNames := slots, isGenexp, qual := qual ++ ".<locals>."
                                       globals := HashSet.ofList globals } :: s.scopes }
  for n in nonlocals do
    if (← capture 0 n).isNone then err s!"SyntaxError: no binding for nonlocal '{n}' found"
  let blk ← block (stmts body)
  let sc ← scope
  modify fun s => { s with scopes := s.scopes.tail, line := saved.line, tmp := saved.tmp }
  let doc := match body with
    | .expr (.constant (.string d) _) _ :: _ => some d
    | _ => none
  let npos := ps.posOnlyArgs.length + ps.args.length
  let info : CodeInfo := {
    name, qual, file := saved.file, line := sp.start.line, params := params.toArray
    nposonly := ps.posOnlyArgs.length, npos, nkw := ps.kwOnlyArgs.length
    hasVar := ps.varArg.isSome, hasKw := ps.kwArg.isSome
    slotNames := sc.slotNames, cells := sc.cells, caps := sc.caps, kind, doc }
  return .fn (.mk info blk) dflts kwDflts ann

/-- Code evaluating annotations on demand, in the namespace of the current frame. -/
partial def annCode (anns : List (String × Expr)) : CM Code := do
  let saved ← get
  modify fun s => { s with scopes := { kind := .cls } :: s.scopes }
  let blk ← block do
    let items ← anns.toArray.mapM fun (n, x) => do
      -- `*args: *Ts` and suspensions have no value to compute
      let x := match x with | .starred x _ => x | x => x
      let x := match x with
        | .constant (.string _) _ => x
        | _ => if susp x then .constant (.string (exprText x)) sp0 else x
      return (n, ← expr x, exprText x)
    emit (.ret (.annDict items))
  let sc ← scope
  modify fun s => { s with scopes := s.scopes.tail }
  return .mk { name := "__annotate__", qual := "__annotate__", file := saved.file, slotNames := sc.slotNames
               cells := sc.cells, caps := sc.caps, useNs := true } blk

partial def target (t : Expr) (inComp : Bool := false) : CM T := do
  match t with
  | .name n _ =>
    if n.startsWith "$" then tmpT n
    else if inComp then
      match (← scope).overlays.findSome? (·[n]?) with
      | some s => return .loc s
      | none => storeName n
    else storeName n
  | .attribute o n _ => return .attr (← expr o) (← mangle n)
  | .subscript o i _ => return .sub (← expr o) (← expr i)
  | .tuple es _ | .list_ es _ => do
    let ts ← es.toArray.mapM fun e => match e with
      | .starred e _ => target e inComp
      | e => target e inComp
    return .seq ts (es.findIdx? fun e => match e with | .starred .. => true | _ => false)
  | .starred .. => err "SyntaxError: starred assignment target must be in a list or tuple"
  | _ => err "SyntaxError: cannot assign to expression"

-- ------------------------------------------------------------
-- Suspension points
-- ------------------------------------------------------------

partial def saveTmp (e : Expr) : CM Expr := do
  match e with
  | .constant .. => return e
  | .name n _ => if n.startsWith "$" then return e
  | _ => pure ()
  let t ← freshTmp
  emit (.assign #[← tmpT t] (← expr e))
  return nm t

/-- Hoist a sequence evaluated left to right. -/
partial def hoistSeq (es : List Expr) : CM (List Expr) := do
  match es with
  | [] => return []
  | e :: rest =>
    let later := rest.any susp
    let e ← match e with
      | .starred x s => do
        let x ← hoist x
        pure (.starred (← if later then saveTmp x else pure x) s)
      | e => do
        let e ← hoist e
        if later then saveTmp e else pure e
    return e :: (← hoistSeq rest)

/-- Emit statements performing the suspensions inside `e`; the result is suspension-free. -/
partial def hoist (e : Expr) : CM Expr := do
  if !susp e then return e
  let bad {α : Type} : CM α := err "SyntaxError: unexpected suspension"
  match e with
  | .yield_ v s => do
    let v ← hoist (v.getD (.constant .none_ s))
    let t ← freshTmp
    emit (.yield_ (← tmpT t) (← expr v)) true
    return nm t
  | .yieldFrom v _ => do
    let v ← hoist v
    let t ← freshTmp
    emit (.yieldFrom (← tmpT t) (← expr v) false) true
    return nm t
  | .await_ v _ => do
    let v ← hoist v
    let t ← freshTmp
    emit (.yieldFrom (← tmpT t) (← expr v) true) true
    return nm t
  | .binOp a op b s => match ← hoistSeq [a, b] with
    | [a, b] => return .binOp a op b s
    | _ => bad
  | .unaryOp op a s => return .unaryOp op (← hoist a) s
  | .boolOp op es s => do
    match es with
    | [] => bad
    | [x] => hoist x
    | x :: rest =>
      let t ← freshTmp
      let tt ← tmpT t
      emit (.assign #[tt] (← expr (← hoist x)))
      let b ← block do emit (.assign #[tt] (← expr (← hoist (.boolOp op rest s))))
      let c := E.loc (match tt with | .loc i => i | _ => 0) t
      match op with
      | .and_ => emit (.ite c b default) b.susp
      | .or_ => emit (.ite c default b) b.susp
      return nm t
  | .compare a cs s => do
    match ← hoistSeq (a :: cs.map (·.2)) with
    | a :: r => return .compare a ((cs.map (·.1)).zip r) s
    | [] => bad
  | .call f args kws s => do
    let all ← hoistSeq (f :: args ++ kws.map (·.value))
    match all with
    | f :: r =>
      let vs := r.drop args.length
      return .call f (r.take args.length) ((kws.zip vs).map fun (k, v) => .mk k.name v k.span) s
    | [] => bad
  | .attribute o n s => return .attribute (← hoist o) n s
  | .subscript o i s => match ← hoistSeq [o, i] with
    | [o, i] => return .subscript o i s
    | _ => bad
  | .starred x s => return .starred (← hoist x) s
  | .ifExp c a b _ => do
    let c ← expr (← hoist c)
    let t ← freshTmp
    let tt ← tmpT t
    let x ← block do emit (.assign #[tt] (← expr (← hoist a)))
    let y ← block do emit (.assign #[tt] (← expr (← hoist b)))
    emit (.ite c x y) (x.susp || y.susp)
    return nm t
  | .tuple es s => return .tuple (← hoistSeq es) s
  | .list_ es s => return .list_ (← hoistSeq es) s
  | .set_ es s => return .set_ (← hoistSeq es) s
  | .dict ps s => do
    let vs ← hoistSeq (ps.flatMap fun (k, v) => k.toList ++ [v])
    let rec back : List (Option Expr × Expr) → List Expr → List (Option Expr × Expr)
      | (some _, _) :: ps, k :: v :: r => (some k, v) :: back ps r
      | (none, _) :: ps, v :: r => (none, v) :: back ps r
      | _, _ => []
    return .dict (back ps vs) s
  | .slice a b c s => return .slice (← a.mapM hoist) (← b.mapM hoist) (← c.mapM hoist) s
  | .fstring ps s => return .fstring (← hoistSeq ps) s
  | .formattedValue x c sp s => return .formattedValue (← hoist x) c (← sp.mapM hoist) s
  | .namedExpr t v s => return .namedExpr t (← hoist v) s
  | .listComp x gs s => hoistComp (.list_ [] s) gs fun t => return .call (.attribute t "append" s) [← hoist x] [] s
  | .setComp x gs s => hoistComp (.call (nm "set") [] [] s) gs fun t => return .call (.attribute t "add" s) [← hoist x] [] s
  | .dictComp k v gs s => hoistComp (.dict [] s) gs fun t => do
    match ← hoistSeq [k, v] with
    | [k, v] => return .call (.attribute t "__setitem__" s) [k, v] [] s
    | _ => bad
  | .generatorExp x gs s => match gs with
    | g :: r => return .generatorExp x (.mk g.target (← hoist g.iter) g.ifs g.isAsync :: r) s
    | [] => bad
  | _ => bad

/-- A comprehension containing suspensions becomes explicit loops filling a temporary. -/
partial def hoistComp (init : Expr) (gs : List Comprehension) (add : Expr → CM Expr) : CM Expr := do
  let t ← freshTmp
  emit (.assign #[← tmpT t] (← expr init))
  let first ← match gs with
    | g :: _ => saveTmp (← hoist g.iter)
    | [] => err "empty comprehension"
  discard <| pushOverlay (gs.flatMap fun g => targetNames g.target)
  let rec ifs : List Expr → CM Unit → CM Unit
    | [], k => k
    | c :: r, k => do
      let c ← expr (← hoist c)
      let b ← block (ifs r k)
      emit (.ite c b default) b.susp
  let rec go (first : Option Expr) : List Comprehension → CM Unit
    | [] => do emit (.expr (← expr (← add (nm t))))
    | g :: r => do
      let it := first.getD g.iter
      let tgt ← target g.target true
      if g.isAsync then asyncFor tgt it (ifs g.ifs (go none r)) (pure ())
      else
        let it ← expr (← hoist it)
        let b ← block (ifs g.ifs (go none r))
        emit (.for_ tgt it b default) b.susp
  go (some first) gs
  popOverlay
  return nm t

partial def asyncFor (t : T) (it : Expr) (body orelse : CM Unit) : CM Unit := do
  let i ← freshTmp
  let x ← freshTmp
  emit (.assign #[← tmpT i] (.call (.glob "__async_iter__") #[← expr (← hoist it)]))
  let ie ← expr (nm i)
  let xt ← tmpT x
  let xe ← expr (nm x)
  let loop ← block do
    let b ← block (emit (.yieldFrom xt (.meth ie "__anext__" #[]) true) true)
    let h ← block do orelse; emit .brk
    emit (.try_ b #[.mk (some (.glob "StopAsyncIteration")) none h] default default false) true
    emit (.assign #[t] xe)
    body
  emit (.loop (.const (.bool true)) loop default) true

-- ------------------------------------------------------------
-- Statements
-- ------------------------------------------------------------

partial def stmts (ss : List Stmt) : CM Unit := ss.forM stmt

/-- Hoist, then compile. -/
partial def hexpr (e : Expr) : CM E := do expr (← hoist e)

partial def at_ (sp : SourceSpan) : CM Unit :=
  if sp.start.line == 0 then pure () else modify fun s => { s with line := sp.start.line }

partial def decorate (decos : List Expr) (mk : CM E) : CM E := do
  let ds ← decos.mapM hexpr
  let e ← mk
  return ds.reverse.foldl (fun e d => .call d #[e]) e

partial def withItems (is_ : List WithItem) (body : CM Unit) : CM Unit := do
  match is_ with
  | [] => body
  | i :: rest =>
    let c ← hexpr i.contextExpr
    let t ← i.optionalVars.mapM (target ·)
    let b ← block (withItems rest body)
    emit (.with_ c t b) b.susp

partial def stmt (s : Stmt) : CM Unit := do
  match s with
  | .expr (.constant ..) _ => pure ()
  | .expr e sp => at_ sp; match e with
    | .yield_ .. | .yieldFrom .. | .await_ .. => discard (hoist e)
    | _ => emit (.expr (← hexpr e))
  | .assign ts v sp => at_ sp; do
    let v ← hexpr v
    emit (.assign (← ts.toArray.mapM (target ·)) v)
  | .augAssign t op v sp => at_ sp; do
    let v ← hexpr v
    emit (.aug (← target t) op v)
  | .annAssign t _ v _ sp => at_ sp; do
    if let some v := v then
      let v ← hexpr v
      emit (.assign #[← target t] v)
  | .return_ v sp => at_ sp; do
    let e ← match v with
      | some v => hexpr v
      | none => pure (.const .none)
    emit (.ret e)
  | .delete ts sp => at_ sp; emit (.del (← ts.toArray.mapM (target ·)))
  | .raise_ e c sp => at_ sp; do
    let e ← e.mapM hexpr
    emit (.raise e (← c.mapM hexpr))
  | .assert_ e m sp => at_ sp; do
    let e ← hexpr e
    emit (.assert e (← m.mapM hexpr))
  | .import_ as_ sp => at_ sp; for a in as_ do
      let root := (a.name.splitOn ".").head!
      emit (.import_ a.name a.asName.isSome (← storeName (a.asName.getD root)))
  | .importFrom m as_ lvl sp => at_ sp; do
    match as_ with
    | [⟨"*", _, _⟩] => emit (.importStar (m.getD "") (lvl.getD 0))
    | _ => emit (.importFrom (m.getD "") (lvl.getD 0)
        (← as_.toArray.mapM fun a => return (a.name, ← storeName (a.asName.getD a.name))))
  | .if_ c a b sp => at_ sp; do
    let c ← hexpr c
    let a ← block (stmts a)
    let b ← block (stmts b)
    emit (.ite c a b) (a.susp || b.susp)
  | .while_ c b e sp => at_ sp; do
    if susp c then
      let blk ← block do
        let c ← hexpr c
        let stop ← block do stmts e; emit .brk
        emit (.ite c default stop) stop.susp
        stmts b
      emit (.loop (.const (.bool true)) blk default) blk.susp
    else
      let c ← expr c
      let b ← block (stmts b)
      let e ← block (stmts e)
      emit (.loop c b e) (b.susp || e.susp)
  | .for_ t it b e sp => at_ sp; do
    let it ← hexpr it
    let t ← target t
    let b ← block (stmts b)
    let e ← block (stmts e)
    emit (.for_ t it b e) (b.susp || e.susp)
  | .asyncFor t it b e sp => at_ sp; do
    let t ← target t
    asyncFor t it (stmts b) (stmts e)
  | .with_ is_ b sp => at_ sp; withItems is_ (stmts b)
  | .asyncWith is_ b sp => at_ sp; do
    match is_ with
    | [] => stmts b
    | i :: rest =>
      let m ← freshTmp
      let ok ← freshTmp
      let x ← freshTmp
      let (m, okE, x) := (nm m, nm ok, nm x)
      let asg (t v : Expr) : Stmt := .assign [t] v sp
      let exit (args : List Expr) : Expr := .await_ (.call (.attribute m "__aexit__" sp) args [] sp) sp
      let none_ : Expr := .constant .none_ sp
      stmt (asg m i.contextExpr)
      let enter : Expr := .await_ (.call (.attribute m "__aenter__" sp) [] [] sp) sp
      stmt (match i.optionalVars with | some t => asg t enter | none => .expr enter sp)
      stmt (asg okE (.constant .true_ sp))
      let body : List Stmt := if rest.isEmpty then b else [.asyncWith rest b sp]
      let body ← block (stmts body)
      let xt ← target x
      let h ← block do
        stmt (asg okE (.constant .false_ sp))
        stmt (.if_ (.unaryOp .not_ (exit [.attribute x "__class__" sp, x, none_]) sp) [.raise_ (some x) none sp] [] sp)
      let inner ← block (emit (.try_ body #[.mk (some (.glob "BaseException")) none (← block do
          emit (.assign #[xt] (.call (.glob "__handled__") #[])); let .mk ss ls s := h; for (a, l) in ss.zip ls do
            modify fun st => { st with line := l }
            emit a s)] default default false) (body.susp || h.susp))
      let fin ← block (stmt (.if_ okE [.expr (exit [none_, none_, none_]) sp] [] sp))
      emit (.try_ inner #[] default fin false) true
  | .try_ b hs e f sp => at_ sp; tryStmt b hs e f false
  | .tryStar_ b hs e f sp => at_ sp; tryStmt b hs e f true
  | .functionDef f => at_ f.span; do
    let e ← decorate f.decoratorList (func f.name f.args f.body f.returns false f.span)
    emit (.assign #[← storeName f.name] e)
  | .asyncFunctionDef f => at_ f.span; do
    let e ← decorate f.decoratorList (func f.name f.args f.body f.returns true f.span)
    emit (.assign #[← storeName f.name] e)
  | .classDef c => at_ c.span; do
    let e ← decorate c.decoratorList (classDef c)
    emit (.assign #[← storeName c.name] e)
  | .global_ ns _ => do
    if (← scope).kind != .func then modScope fun sc => { sc with globals := sc.globals.insertMany ns }
  | .nonlocal_ .. | .pass_ _ => pure ()
  | .break_ sp => at_ sp; emit .brk
  | .continue_ sp => at_ sp; emit .cont
  | .match_ e cs sp => at_ sp; do
    let e ← hexpr e
    let cs ← cs.toArray.mapM fun c => do
      let p ← pat c.pattern
      let g ← c.guard.mapM expr
      return C.mk p g (← block (stmts c.body))
    emit (.match_ e cs) (cs.any fun (.mk _ _ b) => b.susp)
  | .typeAlias n v sp => at_ sp; do
    let code ← annCode [(n, v)]
    emit (.assign #[← storeName n] (.call (.glob "__typealias__") #[.const (.str n), .fn code #[] #[] none]))

partial def tryStmt (b : List Stmt) (hs : List ExceptHandler) (e f : List Stmt) (star : Bool) : CM Unit := do
  let b ← block (stmts b)
  let hs ← hs.toArray.mapM fun h => do
    at_ h.span
    let t ← h.type_.mapM expr
    let n ← h.name.mapM storeName
    return H.mk t n (← block (stmts h.body))
  let e ← block (stmts e)
  let f ← block (stmts f)
  emit (.try_ b hs e f star) (b.susp || e.susp || f.susp || hs.any fun (.mk _ _ b) => b.susp)

partial def pat (p : MatchPattern) : CM P := do
  match p with
  | .matchValue e => return .val (← expr e)
  | .matchWildcard => return .wild
  | .matchCapture n p => return .cap (← storeName n) (← p.mapM pat)
  | .matchOr ps => return .or (← ps.toArray.mapM pat)
  | .matchSequence ps => return .seq (← ps.toArray.mapM pat)
  | .matchStar n => return .star (← n.mapM storeName)
  | .matchClass c pos ns ps => return .cls (← expr c) (← pos.toArray.mapM pat) ns.toArray (← ps.toArray.mapM pat)
  | .matchMapping ks ps r => return .map (← ks.toArray.mapM expr) (← ps.toArray.mapM pat) (← r.mapM storeName)

partial def classDef (c : ClassDef) : CM E := do
  let bases ← c.bases.toArray.mapM hexpr
  let kw ← c.keywords.toArray.mapM fun k => return (k.name, ← hexpr k.value)
  let saved ← get
  let qual := (← scope).qual ++ c.name
  modify fun s => { s with cls := some c.name
                           scopes := { kind := .cls, qual := qual ++ ".", slotNames := #["__class__"], cells := #[0]
                                       names := HashMap.ofList [("__class__", 0)] } :: s.scopes }
  let blk ← block do
    if let .expr (.constant (.string d) _) _ :: _ := c.body then emit (.assign #[.name "__doc__"] (.const (.str d)))
    stmts c.body
    let anns := c.body.filterMap fun s => match s with
      | .annAssign (.name n _) a _ _ _ => some (n, a)
      | _ => none
    if !anns.isEmpty then
      emit (.assign #[.name "__annotate__"] (.fn (← annCode anns) #[] #[] none))
  let sc ← scope
  modify fun s => { s with scopes := s.scopes.tail, cls := saved.cls, line := saved.line, tmp := saved.tmp }
  return .cls (.mk { name := c.name, qual, file := saved.file, line := c.span.start.line, slotNames := sc.slotNames
                     cells := sc.cells, caps := sc.caps } blk) bases kw 0

end

/-- Compile a module, or code run with a separate local namespace when `ns` is set. -/
def module (body : List Stmt) (file : String) (ns : Bool := false) : Except String Code := do
  let go : CM Code := do
    let blk ← block (stmts body)
    let sc ← scope
    return .mk { name := "<module>", qual := "<module>", file, slotNames := sc.slotNames, cells := sc.cells } blk
  let (c, _) ← go.run { scopes := [{ kind := if ns then .cls else .module }], file }
  return c

end LeanPython.VM.Compile
