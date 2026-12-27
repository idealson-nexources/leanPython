/- Symbol tables: which scope every name belongs to. A port of CPython's `symtable.c`,
with the `from __future__` checks of `future.c`. -/
import LeanPython.VM.Tokens
import LeanPython.VM.Value
import Std.Data.HashMap
import Std.Data.HashSet
set_option autoImplicit false

namespace LeanPython.VM.Syn.Symtab
open Std (HashMap HashSet)

inductive Kind where | func | cls | module | annotation | bound | alias | params
  deriving BEq, Inhabited
def Kind.isFn : Kind → Bool | .func | .bound | .alias | .params => true | _ => false

def dGlobal := 1
def dLocal := 2
def dParam := 4
def dNonlocal := 8
def dUse := 16
def dFreeClass := 64
def dImport := 128
def dAnnot := 256
def dCompIter := 512
def dTypeParam := 1024
def dCompCell := 2048
def dBound := dLocal ||| dParam ||| dImport ||| dTypeParam
/-- Scopes, stored above the flags. -/
def sLocal := 1
def sGlobalExp := 2
def sGlobalImp := 3
def sFree := 4
def sCell := 5
@[inline] def has (f m : Nat) : Bool := f &&& m != 0
@[inline] def scopeBits (f : Nat) : Nat := (f >>> 12) &&& 15

structure Ste where
  name : String
  kind : Kind
  p : Sp
  syms : HashMap String Nat := {}
  /-- Names in order of appearance. -/
  order : Array String := #[]
  params : Array String := #[]
  kids : Array Nat := #[]
  nested : Bool := false
  free : Bool := false
  childFree : Bool := false
  gen : Bool := false
  coro : Bool := false
  varargs : Bool := false
  varkw : Bool := false
  returnsValue : Bool := false
  needsClass : Bool := false
  needsClassdict : Bool := false
  /-- 1 list, 2 set, 3 dict, 4 generator expression. -/
  comp : Nat := 0
  compTarget : Bool := false
  compIter : Nat := 0
  inlined : Bool := false
  seesClass : Bool := false
  mangled : Option (HashSet String) := none
  directives : Array (String × Sp) := #[]
  /-- Children already used by the compiler. -/
  used : Array Bool := #[]
  cursor : Nat := 0
instance : Inhabited Ste := ⟨{ name := "", kind := .module, p := {} }⟩

structure Table where
  all : Cell (Array Ste)
  stack : Cell (List Nat)
  priv : Cell (Option String)
  future : Bool
  /-- Nesting of the expression being visited, and how far it may go. -/
  depth : Nat := 0
  most : Nat := 10000

abbrev SM := ReaderT Table (EIO Err)

def err {α : Type} (m : String) (p : Sp) : SM α := throw { msg := m, p, at_ := fromSymtab }

def mangleWith (cls : Option String) (n : String) : String :=
  match cls with
  | none => n
  | some c =>
    if !n.startsWith "__" || n.endsWith "__" || n.contains '.' then n else
    let c := (c.dropWhile (· == '_')).toString
    if c.isEmpty then n else "_" ++ c ++ n
/-- Name mangling in a scope: around a generic class only the type parameters are private. -/
def mangleIn (priv : Option String) (s : Ste) (n : String) : String :=
  match s.mangled with
  | some m => if m.contains n then mangleWith priv n else n
  | none => mangleWith priv n

def ste (i : Nat) : SM Ste := return (← (← read).all.get)[i]!
def cur : SM Nat := return (← (← read).stack.get).head!
def modAt (i : Nat) (f : Ste → Ste) : SM Unit := do (← read).all.modify (·.modify i f)
def modCur (f : Ste → Ste) : SM Unit := do modAt (← cur) f
def curSte : SM Ste := do ste (← cur)

def enter (name : String) (kind : Kind) (p : Sp) : SM Nat := do
  let t ← read
  let prev := (← t.stack.get).head?
  let id := (← t.all.get).size
  let mut s : Ste := { name, kind, p }
  if let some i := prev then
    let q ← ste i
    s := { s with nested := q.nested || q.kind.isFn, compIter := q.compIter, mangled := if kind == .cls then none else q.mangled }
    if kind != .annotation then modAt i fun q => { q with kids := q.kids.push id }
  t.all.modify (·.push s)
  t.stack.modify (id :: ·)
  return id
def exit : SM Unit := do (← read).stack.modify (·.tail)
def inBlock (name : String) (kind : Kind) (p : Sp) (x : SM Unit) : SM Unit := do
  discard <| enter name kind p
  x
  exit

def flagsOf (i : Nat) (n : String) : SM Nat := do
  let s ← ste i
  return s.syms[mangleIn (← (← read).priv.get) s n]?.getD 0

/-- Add a definition to scope `i`; mangling follows the current scope. -/
def defAt (i : Nat) (n : String) (flag : Nat) (p : Sp) : SM Unit := do
  let m := mangleIn (← (← read).priv.get) (← curSte) n
  let s ← ste i
  let old := s.syms[m]?
  let v := old.getD 0
  if has flag dParam && has v dParam then err s!"duplicate argument '{n}' in function definition" p
  if has flag dTypeParam && has v dTypeParam then err s!"duplicate type parameter '{n}'" p
  let mut w := v ||| flag
  if s.compTarget then
    if has w (dGlobal ||| dNonlocal) then err s!"comprehension inner loop cannot rebind assignment expression target '{n}'" p
    w := w ||| dCompIter
  -- release our reference, so the update happens in place
  let _ := s
  modAt i fun s => { s with syms := s.syms.insert m w, order := if old.isNone then s.order.push m else s.order
                            params := if has flag dParam then s.params.push m else s.params }
  if has flag dGlobal && !has flag dParam then
    let g := (← ste 0).syms[m]?
    modAt 0 fun s => { s with syms := s.syms.insert m (g.getD 0 ||| flag), order := if g.isNone then s.order.push m else s.order }
def define (n : String) (flag : Nat) (p : Sp) : SM Unit := do
  if has flag dTypeParam then
    if (← curSte).mangled.isSome then modCur fun s => { s with mangled := s.mangled.map (·.insert n) }
  defAt (← cur) n flag p

def directive (n : String) (p : Sp) : SM Unit := do
  let m := mangleIn (← (← read).priv.get) (← curSte) n
  modCur fun s => { s with directives := s.directives.push (m, p) }

def notInAnnotation (what : String) (p : Sp) : SM Unit := do
  match (← curSte).kind with
  | .annotation => err s!"{what} cannot be used within an annotation" p
  | .bound => err s!"{what} cannot be used within a TypeVar bound" p
  | .alias => err s!"{what} cannot be used within a type alias" p
  | .params => err s!"{what} cannot be used within the definition of a generic" p
  | _ => pure ()

/-- Scope receiving the target of `:=` inside a comprehension. -/
partial def extendNamed (n : String) (p : Sp) : SM Unit := do
  for i in ← (← read).stack.get do
    let s ← ste i
    if s.comp > 0 then
      let f ← flagsOf i n
      if has f dCompIter && has f dLocal then err s!"assignment expression cannot rebind comprehension iteration variable '{n}'" p
      continue
    match s.kind with
    | .func =>
      if has (← flagsOf i n) dGlobal then define n dGlobal p else define n dNonlocal p
      directive n p
      return ← defAt i n dLocal p
    | .module =>
      define n dGlobal p
      directive n p
      return ← defAt i n dGlobal p
    | .cls => err "assignment expression within a comprehension cannot be used in a class body" p
    | .params => err "assignment expression within a comprehension cannot be used within the definition of a generic" p
    | .alias => err "assignment expression within a comprehension cannot be used in a type alias" p
    | .bound => err "assignment expression within a comprehension cannot be used in a TypeVar bound" p
    | .annotation => pure ()

mutual
partial def expr (e : Expr) : SM Unit := withReader (fun t => { t with depth := t.depth + 1 }) do
  if (← read).depth > (← read).most then throw { msg := "RecursionError: maximum recursion depth exceeded during compilation", p := {} }
  match e with
  | .name n p =>
    define n dUse p
    if n == "super" && (← curSte).kind.isFn then define "__class__" dUse p
  | .constant .. => pure ()
  | .binOp a _ b _ => expr a; expr b
  | .subscript a b _ => expr a; expr b
  | .unaryOp _ a _ | .attribute a _ _ | .starred a _ => expr a
  | .boolOp _ es _ | .fstring es _ | .tuple es _ | .list_ es _ | .set_ es _ => es.forM expr
  | .compare a r _ => expr a; r.forM fun (_, x) => expr x
  | .call f as_ ks _ => expr f; as_.forM expr; ks.forM fun k => expr k.value
  | .ifExp a b c _ => expr a; expr b; expr c
  | .lambda_ a b p =>
    if (← curSte).seesClass then err "Cannot use lambda in annotation scope within class scope" p
    a.defaults.forM expr
    a.kwDefaults.forM (·.forM expr)
    inBlock "lambda" .func p do params a; expr b
  | .listComp x gs p => comp "listcomp" 1 gs x none p
  | .setComp x gs p => comp "setcomp" 2 gs x none p
  | .dictComp k v gs p => comp "dictcomp" 3 gs k (some v) p
  | .generatorExp x gs p => comp "genexpr" 4 gs x none p
  | .await_ x p =>
    notInAnnotation "await expression" p
    expr x
    modCur ({ · with coro := true })
  | .yield_ x p =>
    notInAnnotation "yield expression" p
    x.forM expr
    yielded p
  | .yieldFrom x p =>
    notInAnnotation "yield expression" p
    expr x
    yielded p
  | .formattedValue x _ s _ => expr x; s.forM expr
  | .namedExpr t v p =>
    notInAnnotation "named expression" p
    let s ← curSte
    if s.compIter > 0 then err "assignment expression cannot be used in a comprehension iterable expression" p
    if s.comp > 0 then if let .name n q := t then extendNamed n q
    expr v
    target t
  | .slice a b c _ => a.forM expr; b.forM expr; c.forM expr
  | .dict ps _ => ps.forM (fun (k, _) => k.forM expr); ps.forM fun (_, v) => expr v
where
  yielded (p : Sp) : SM Unit := do
    modCur ({ · with gen := true })
    match (← curSte).comp with
    | 0 => pure ()
    | k => err s!"'yield' inside {["list comprehension", "set comprehension", "dict comprehension", "generator expression"][k - 1]!}" p

/-- Expression in store or delete context. -/
partial def target (e : Expr) : SM Unit := do
  match e with
  | .name n p => define n dLocal p
  | .tuple es _ | .list_ es _ => es.forM target
  | .starred x _ => target x
  | e => expr e

partial def comp (name : String) (kind : Nat) (gs : List Comprehension) (x : Expr) (v : Option Expr) (p : Sp) : SM Unit := do
  if (← curSte).seesClass then err "Cannot use comprehension in annotation scope within class scope" p
  let g :: rest := gs | return
  modCur fun s => { s with compIter := s.compIter + 1 }
  expr g.iter
  modCur fun s => { s with compIter := s.compIter - 1 }
  discard <| enter name .func p
  modCur ({ · with comp := kind, coro := g.isAsync })
  define ".0" dParam p
  tgt g.target
  g.ifs.forM expr
  for h in rest do
    tgt h.target
    modCur fun s => { s with compIter := s.compIter + 1 }
    expr h.iter
    modCur fun s => { s with compIter := s.compIter - 1 }
    h.ifs.forM expr
    if h.isAsync then modCur ({ · with coro := true })
  v.forM expr
  expr x
  modCur ({ · with gen := kind == 4 })
  let isAsync := (← curSte).coro && kind != 4
  exit
  if isAsync then modCur ({ · with coro := true })
where
  tgt (t : Expr) : SM Unit := do
    modCur ({ · with compTarget := true })
    target t
    modCur ({ · with compTarget := false })

partial def params (a : Arguments) : SM Unit := do
  for x in a.posOnlyArgs ++ a.args ++ a.kwOnlyArgs do define x.name dParam x.p
  if let some x := a.varArg then define x.name dParam x.p; modCur ({ · with varargs := true })
  if let some x := a.kwArg then define x.name dParam x.p; modCur ({ · with varkw := true })
end

def annotation (e : Expr) : SM Unit := do
  if (← read).future then inBlock "_annotation" .annotation e.p (expr e) else expr e

def annotations (a : Arguments) (returns : Option Expr) (p : Sp) : SM Unit := do
  let all := do
    for x in a.posOnlyArgs ++ a.args ++ a.varArg.toList ++ a.kwArg.toList ++ a.kwOnlyArgs do x.annotation.forM expr
  if (← read).future then inBlock "_annotation" .annotation p all else all
  returns.forM annotation

partial def pattern (q : MatchPattern) : SM Unit := do
  match q with
  | .matchValue e _ => expr e
  | .matchSingleton .. => pure ()
  | .matchClass c ps _ ks _ => expr c; ps.forM pattern; ks.forM pattern
  | .matchSequence ps _ | .matchOr ps _ => ps.forM pattern
  | .matchStar n p => n.forM (define · dLocal p)
  | .matchMapping ks ps r p => ks.forM expr; ps.forM pattern; r.forM (define · dLocal p)
  | .matchAs q n p => q.forM pattern; n.forM (define · dLocal p)

def typeParam (t : TypeParam) : SM Unit := do
  if t.name == "__classdict__" then err s!"reserved name '{t.name}' cannot be used for type parameter" t.p
  define t.name (dTypeParam ||| dLocal) t.p
  if let some b := t.bound then
    let sees := (← curSte).seesClass
    inBlock t.name .bound t.p do
      modCur ({ · with seesClass := sees })
      if sees then define "__classdict__" dUse b.p
      expr b

/-- Enter the scope holding type parameters. -/
def enterParams (name : String) (isCls hasDefaults hasKw : Bool) (p : Sp) : SM Unit := do
  let inCls := (← curSte).kind == .cls
  discard <| enter name .params p
  if inCls then
    modCur ({ · with seesClass := true })
    define "__classdict__" dUse p
  if isCls then
    for n in [".type_params", ".generic_base"] do define n dLocal p; define n dUse p
  if hasDefaults then define ".defaults" dParam p
  if hasKw then define ".kwdefaults" dParam p

mutual
partial def stmt (s : Stmt) : SM Unit := do
  match s with
  | .functionDef f => function f false
  | .asyncFunctionDef f => function f true
  | .classDef c =>
    define c.name dLocal c.p
    c.decos.forM expr
    let t ← read
    let saved ← t.priv.get
    let generic := !c.tps.isEmpty
    if generic then
      enterParams c.name true false false c.p
      t.priv.set (some c.name)
      modCur ({ · with mangled := some {} })
      c.tps.forM typeParam
    c.bases.forM expr
    c.keywords.forM fun k => expr k.value
    discard <| enter c.name .cls c.p
    t.priv.set (some c.name)
    if generic then
      define "__type_params__" dLocal c.p
      define ".type_params" dUse c.p
    c.body.forM stmt
    exit
    if generic then exit
    t.priv.set saved
  | .typeAlias n tps v p =>
    target n
    let name := match n with | .name n _ => n | _ => ""
    let inCls := (← curSte).kind == .cls
    if !tps.isEmpty then
      enterParams name false false false p
      tps.forM typeParam
    inBlock name .alias p do
      modCur ({ · with seesClass := inCls })
      if inCls then define "__classdict__" dUse v.p
      expr v
    if !tps.isEmpty then exit
  | .return_ v _ =>
    if let some v := v then
      expr v
      modCur ({ · with returnsValue := true })
  | .delete ts _ => ts.forM target
  | .assign ts v _ => ts.forM target; expr v
  | .annAssign t a v simple p =>
    match t with
    | .name n q =>
      let i ← cur
      let f ← flagsOf i n
      if has f (dGlobal ||| dNonlocal) && i != 0 && simple then
        err s!"annotated name '{n}' can't be {if has f dGlobal then "global" else "nonlocal"}" p
      if simple then define n (dAnnot ||| dLocal) q
      else if v.isSome then define n dLocal q
    | t => expr t
    annotation a
    v.forM expr
  | .augAssign t _ v _ => target t; expr v
  | .for_ t it b e _ | .asyncFor t it b e _ => target t; expr it; b.forM stmt; e.forM stmt
  | .while_ c b e _ | .if_ c b e _ => expr c; b.forM stmt; e.forM stmt
  | .match_ e cs _ =>
    expr e
    for c in cs do
      pattern c.pattern
      c.guard.forM expr
      c.body.forM stmt
  | .raise_ e c _ => e.forM expr; c.forM expr
  | .try_ b hs e f _ | .tryStar_ b hs e f _ =>
    b.forM stmt
    e.forM stmt
    for h in hs do
      h.type_.forM expr
      h.name.forM (define · dLocal h.p)
      h.body.forM stmt
    f.forM stmt
  | .assert_ e m _ => expr e; m.forM expr
  | .import_ as_ _ => for a in as_ do define ((a.asName.getD a.name).splitOn ".").head! dImport a.p
  | .importFrom _ as_ _ _ =>
    for a in as_ do
      if a.name == "*" then
        if (← curSte).kind != .module then err "import * only allowed at module level" a.p
      else define (((a.asName.getD a.name).splitOn ".").head!) dImport a.p
  | .global_ ns p => for n in ns do declare n dGlobal "global" p
  | .nonlocal_ ns p => for n in ns do declare n dNonlocal "nonlocal" p
  | .expr e _ => expr e
  | .with_ is_ b _ | .asyncWith is_ b _ =>
    for i in is_ do
      expr i.contextExpr
      i.optionalVars.forM target
    b.forM stmt
  | .pass_ _ | .break_ _ | .continue_ _ => pure ()
where
  declare (n : String) (flag : Nat) (what : String) (p : Sp) : SM Unit := do
    let f ← flagsOf (← cur) n
    if has f (dParam ||| dLocal ||| dUse ||| dAnnot) then
      err (if has f dParam then s!"name '{n}' is parameter and {what}"
        else if has f dUse then s!"name '{n}' is used prior to {what} declaration"
        else if has f dAnnot then s!"annotated name '{n}' can't be {what}"
        else s!"name '{n}' is assigned to before {what} declaration") p
    define n flag p
    directive n p

partial def function (f : FunctionDef) (isAsync : Bool) : SM Unit := do
  define f.name dLocal f.p
  let a := f.args
  a.defaults.forM expr
  a.kwDefaults.forM (·.forM expr)
  f.decos.forM expr
  let generic := !f.tps.isEmpty
  if generic then
    -- CPython only looks at whether there is a list of defaults, and there is always one
    enterParams f.name false true (a.kwDefaults.any (·.isSome)) f.p
    f.tps.forM typeParam
  annotations a f.returns f.p
  inBlock f.name .func f.p do
    if isAsync then modCur ({ · with coro := true })
    params a
    f.body.forM stmt
  if generic then exit
end

-- ============================================================
-- Analysis
-- ============================================================

/-- Names visible from enclosing functions, innermost first: 1 bound, 2 declared global, 3 bound type parameter. -/
abbrev Env := List (HashMap String Nat)
def Env.kind (e : Env) (n : String) : Nat := (e.findSome? (·[n]?)).getD 0

/-- Children, those of inlined comprehensions replacing them. -/
partial def children (t : Table) (i : Nat) : BaseIO (Array Nat) := do
  let mut out := #[]
  for k in (← t.all.get)[i]!.kids do
    if (← t.all.get)[k]!.inlined then out := out ++ (← children t k) else out := out.push k
  return out

partial def analyze (i : Nat) (outer : Option Env) (clsEntry : Option Nat) : SM (HashSet String) := do
  let s ← ste i
  let env := outer.getD []
  let mut scopes : HashMap String Nat := {}
  let mut mine : HashMap String Nat := {}
  let mut free : HashSet String := {}
  let mut isFree := false
  let clsSyms ← match clsEntry with | some c => some <$> (·.syms) <$> ste c | none => pure none
  for n in s.order do
    let f := s.syms[n]!
    if has f dGlobal then
      if has f dNonlocal then bad s s!"name '{n}' is nonlocal and global" n
      scopes := scopes.insert n sGlobalExp
      mine := mine.insert n 2
    else if has f dNonlocal then
      if outer.isNone then bad s "nonlocal declaration not allowed at module level" n
      match env.kind n with
      | 1 => pure ()
      | 3 => bad s s!"nonlocal binding not allowed for type parameter '{n}'" n
      | _ => bad s s!"no binding for nonlocal '{n}' found" n
      scopes := scopes.insert n sFree
      isFree := true
      free := free.insert n
    else if has f dBound then
      scopes := scopes.insert n sLocal
      mine := mine.insert n (if has f dTypeParam then 3 else 1)
    else
      let cf := (clsSyms.bind (·[n]?)).getD 0
      if has cf dGlobal then scopes := scopes.insert n sGlobalExp
      else if has cf dBound && !has cf dNonlocal then scopes := scopes.insert n sGlobalImp
      else
        match env.kind n with
        | 1 | 3 =>
          scopes := scopes.insert n sFree
          isFree := true
          free := free.insert n
        | 2 => scopes := scopes.insert n sGlobalImp
        | _ =>
          if s.nested then isFree := true
          scopes := scopes.insert n sGlobalImp
  let inner : Env := match s.kind with
    | .cls => HashMap.ofList [("__class__", 1), ("__classdict__", 1)] :: env
    | k => if k.isFn then mine :: env
      else mine.fold (init := ({} : HashMap String Nat)) (fun m n k => if k == 2 then m.insert n 2 else m) :: env
  let mut childFree := false
  let mut inlinedCells : HashSet String := {}
  for k in s.kids do
    let c ← ste k
    let ce := if c.seesClass then (if s.kind == .cls then some i else clsEntry) else none
    let mut cf ← analyze k (if s.kind.isFn || s.kind == .cls || outer.isSome then some inner else some inner) ce
    if c.comp > 0 && !c.gen then
      let c ← ste k
      let mut dropCls := false
      for n in c.order do
        let f := c.syms[n]!
        if has f dParam then continue
        let mut sc := scopeBits f
        let only := f &&& 4095
        if sc == sCell || has only dCompCell then inlinedCells := inlinedCells.insert n
        let existing := (← ste i).syms[n]?
        if sc == sFree && s.kind == .cls && n == "__class__" then
          sc := sGlobalImp
          cf := cf.erase n
          dropCls := true
        match existing with
        | none =>
          modAt i fun s => { s with syms := s.syms.insert n only, order := s.order.push n }
          scopes := scopes.insert n sc
        | some e =>
          if has e dBound && s.kind != .cls then
            let t ← read
            let mut used := false
            for g in ← children t k do
              if scopeBits ((← ste g).syms[n]?.getD 0) == sFree then used := true
            if !used then cf := cf.erase n
      let nfree := cf.size > 0
      let drop := dropCls
      modAt k fun c => { c with free := nfree, inlined := true
                                syms := if drop then c.syms.erase "__class__" else c.syms
                                order := if drop then c.order.filter (· != "__class__") else c.order }
    for n in cf do free := free.insert n
    let c ← ste k
    if c.free || c.childFree then childFree := true
  if s.kind.isFn then
    for (n, sc) in scopes.toList do
      if sc == sLocal && (free.contains n || inlinedCells.contains n) then
        scopes := scopes.insert n sCell
        free := free.erase n
  let mut needsClass := false
  let mut needsDict := false
  if s.kind == .cls then
    if free.contains "__class__" then needsClass := true; free := free.erase "__class__"
    if free.contains "__classdict__" then needsDict := true; free := free.erase "__classdict__"
  -- record the results
  let s' ← ste i
  let mut syms := s'.syms
  let mut order := s'.order
  for n in s'.order do
    let mut f := syms[n]!
    if inlinedCells.contains n then f := f ||| dCompCell
    syms := syms.insert n (f ||| (scopes[n]?.getD 0) <<< 12)
  let classLike := s.kind == .cls || s.seesClass
  for n in free do
    match syms[n]? with
    | some f => if classLike then syms := syms.insert n (f ||| dFreeClass)
    | none =>
      if outer.isSome && (env.kind n == 0 || env.kind n == 2) then continue
      syms := syms.insert n (sFree <<< 12)
      order := order.push n
  let (syms', order', cf', nc, nd, fr) := (syms, order, childFree, needsClass, needsDict, isFree)
  modAt i fun s => { s with syms := syms', order := order', childFree := cf', needsClass := nc, needsClassdict := nd, free := fr }
  return free
where
  bad (s : Ste) (m n : String) : SM Unit := do
    match s.directives.find? (·.1 == n) with
    | some (_, p) => err m p
    | none => err m s.p

-- ============================================================
-- `from __future__`
-- ============================================================

def futureNames : List String := ["nested_scopes", "generators", "division", "absolute_import", "with_statement", "print_function",
  "unicode_literals", "barry_as_FLUFL", "generator_stop", "annotations"]

structure Future where
  annotations : Bool := false
  barry : Bool := false
  /-- Flags given to `compile` for the features that are always on now: the code only shows them. -/
  old : Nat := 0
  /-- Range of the last valid `from __future__` statement. -/
  last : Option Sp := none

def future (ss : List Stmt) : Except Err Future := do
  let ss := match ss with
    | .expr (.constant (.string ..) _) _ :: r => r
    | ss => ss
  let mut f : Future := {}
  for s in ss do
    let .importFrom (some "__future__") as_ _ p := s | return f
    for a in as_ do
      if a.name == "annotations" then f := { f with annotations := true }
      else if a.name == "barry_as_FLUFL" then f := { f with barry := true }
      else if a.name == "braces" then throw { msg := "not a chance", p := a.p, at_ := fromSymtab }
      else if !futureNames.contains a.name then throw { msg := s!"future feature {a.name} is not defined", p := a.p, at_ := fromSymtab }
    f := { f with last := some p }
  return f

/-- Build the symbol tables of a module; entry 0 is the module itself. `room`: how deep the stack allows an expression to be: this comes before all that
the compiler does with it, which needs no more. -/
def build (ss : List Stmt) (futureAnn : Bool) (room : Nat) : EIO Err Table := do
  let t : Table := { all := ← mkCell #[], stack := ← mkCell [], priv := ← mkCell none, future := futureAnn, most := min 10000 room }
  let go : SM Unit := do
    discard <| enter "top" .module {}
    ss.forM stmt
    exit
    discard <| analyze 0 none none
  go.run t
  return t

end LeanPython.VM.Syn.Symtab
