/- Instructions of a module: a port of the code generator of CPython 3.12 (`compile.c`), working on the
folded tree. Everything checked while compiling for execution is assumed to hold. -/
import LeanPython.VM.Bytecode.Fold
import LeanPython.VM.Bytecode.Assemble
set_option autoImplicit false

namespace LeanPython.VM.Bytecode.Gen
open Syn Op
open Std (HashMap HashSet)
open Syn.Symtab (Ste has scopeBits sLocal sGlobalExp sGlobalImp sFree sCell)

inductive Scope where | module | cls | func | asyncFunc | lambda | comp | params
  deriving BEq, Inhabited

inductive FbKind where
  | whileLoop | forLoop | tryExcept
  | finallyTry (body : List Stmt)
  | finallyEnd | with_ | asyncWith
  | handler (name : Option String)
  | popValue | excHandler | groupHandler | asyncComp | stopIter

structure Fb where
  kind : FbKind
  block : Nat := 0
  loc : Loc := {}
  exit : Nat := 0

structure Unit' where
  scope : Scope := .module
  ste : Nat := 0
  name : String := ""
  qual : String := ""
  priv : Option String := none
  vars : Names := {}
  cells : Names := {}
  frees : Names := {}
  hidden : HashMap String Bool := {}
  names : Names := {}
  consts : Array K := #[]
  constIx : HashMap K Nat := {}
  first : Nat := 0
  argc : Nat := 0
  posonly : Nat := 0
  kwonly : Nat := 0
  ins : Array Instr := #[]
  labels : Array Int := #[]
  fb : List Fb := []
  inlined : Nat := 0
  nparams : Nat := 0
  deriving Inhabited

structure St where
  u : Unit' := {}
  up : List Unit' := []
  stes : Array Ste
  /-- Table of a scope, by kind and position. -/
  find : HashMap (Nat × Nat) Nat
  out : Array (Option Code)
  optimize : Nat
  interactive : Bool
  topAwait : Bool
  annotations : Bool
  -- the pattern being compiled
  stores : Array String := #[]
  irrefutable : Bool := false
  failPop : Array Nat := #[]
  onTop : Nat := 0

abbrev GM := EStateM String St

inductive Ctx where | load | store | del
  deriving BEq

def loc (p : Sp) : Loc :=
  if p.l == 0 && p.el == 0 && p.c == 0 && p.ec == 0 then noLoc
  else { l := p.l % Fold.tagBase, el := p.el, c := p.c, ec := p.ec }

-- ============================================================
-- Emitting
-- ============================================================

@[inline] def modU (f : Unit' → Unit') : GM Unit := modify fun s => { s with u := f s.u }
@[inline] def getU : GM Unit' := return (← get).u
@[inline] def ste : GM Ste := do let s ← get; return s.stes[s.u.ste]!

def op (l : Loc) (o : Nat) (a : Nat := 0) : GM Unit := modU fun u => { u with ins := u.ins.push { op := o, arg := a, loc := l } }
def label : GM Nat := modifyGet fun s => (s.u.labels.size, { s with u := { s.u with labels := s.u.labels.push (-1) } })
def use (l : Nat) : GM Unit := modU fun u => { u with labels := u.labels.set! l u.ins.size }

/-- Two constants with a NaN in them are never the same. -/
partial def hasNaN : K → Bool
  | .float b => (Float.ofBits b).isNaN
  | .complex a b => (Float.ofBits a).isNaN || (Float.ofBits b).isNaN
  | .tuple ks | .fset ks => ks.any hasNaN
  | _ => false
def addConst (k : K) : GM Nat := do
  let u ← getU
  if hasNaN k then
    modU fun u => { u with consts := u.consts.push k }
    return u.consts.size
  match u.constIx[k]? with
  | some i => return i
  | none =>
    let i := u.consts.size
    modU fun u => { u with consts := u.consts.push k, constIx := u.constIx.insert k i }
    return i
def const (l : Loc) (k : K) : GM Unit := do op l LOAD_CONST (← addConst k)

def mangle (n : String) : GM String := return Symtab.mangleIn (← getU).priv (← ste) n

def addName (n : String) : GM Nat := do
  let (i, t) := (← getU).names.add n
  modU ({ · with names := t })
  return i
/-- Attribute, import and other names that are not variables. -/
def nameOp (l : Loc) (o : Nat) (n : String) : GM Unit := do
  let i ← addName (← mangle n)
  if o == LOAD_ATTR then op l o (i * 2)
  else if o == LOAD_METHOD then op l LOAD_ATTR (i * 2 + 1)
  else if o == LOAD_SUPER_ATTR then op l o (i * 4 + 2)
  else if o == LOAD_SUPER_METHOD then op l LOAD_SUPER_ATTR (i * 4 + 3)
  else if o == LOAD_ZERO_SUPER_ATTR then op l LOAD_SUPER_ATTR (i * 4)
  else if o == LOAD_ZERO_SUPER_METHOD then op l LOAD_SUPER_ATTR (i * 4 + 1)
  else op l o i
def varOp (l : Loc) (o : Nat) (n : String) : GM Unit := do
  let (i, t) := (← getU).vars.add n
  modU ({ · with vars := t })
  op l o i
def cellOp (l : Loc) (o : Nat) (n : String) : GM Unit := do
  let u ← getU
  -- `dict_add_o` numbers a new name after those of the same table
  let (i, t) := u.cells.add n
  modU ({ · with cells := t })
  op l o i
def freeOp (l : Loc) (o : Nat) (n : String) : GM Unit := do
  let u ← getU
  match u.frees.map[n]? with
  | some i => op l o (u.cells.arr.size + i)
  | none => throw s!"free variable '{n}' not found"

def scopeOf (s : Ste) (n : String) : Nat := scopeBits (s.syms[n]?.getD 0)

/-- `compiler_nameop` -/
def name (l : Loc) (n : String) (cx : Ctx) : GM Unit := do
  let n ← mangle n
  let s ← ste
  let u ← getU
  let sc := scopeOf s n
  let isFn := s.kind.isFn
  let deref (free : Bool) : GM Unit := do
    let v := if free then freeOp else cellOp
    match cx with
    | .load =>
      if s.kind == .cls && u.inlined == 0 then
        op l LOAD_LOCALS
        v l LOAD_FROM_DICT_OR_DEREF n
      else if s.seesClass then
        freeOp l LOAD_DEREF "__classdict__"
        v l LOAD_FROM_DICT_OR_DEREF n
      else v l LOAD_DEREF n
    | .store => v l STORE_DEREF n
    | .del => v l DELETE_DEREF n
  if sc == sFree then deref true
  else if sc == sCell then deref false
  else if sc == sLocal && (isFn || u.hidden[n]? == some true) then
    varOp l (match cx with | .load => LOAD_FAST | .store => STORE_FAST | .del => DELETE_FAST) n
  else if sc == sGlobalExp || (sc == sGlobalImp && isFn) then
    match cx with
    | .load =>
      if s.seesClass && sc == sGlobalImp then
        freeOp l LOAD_DEREF "__classdict__"
        op l LOAD_FROM_DICT_OR_GLOBALS (← addName n)
      else op l LOAD_GLOBAL ((← addName n) * 2)
    | .store => op l STORE_GLOBAL (← addName n)
    | .del => op l DELETE_GLOBAL (← addName n)
  else
    let i ← addName n
    match cx with
    | .load => if s.kind == .cls && u.inlined > 0 then op l LOAD_GLOBAL (i * 2) else op l LOAD_NAME i
    | .store => op l STORE_NAME i
    | .del => op l DELETE_NAME i

-- ============================================================
-- Scopes
-- ============================================================

def sorted (s : Ste) (scope flag : Nat) : Names := Id.run do
  let mut t : Names := {}
  let ns := (s.syms.toArray.filter fun (_, v) => scopeBits v == scope || has v flag).map (·.1)
  for n in ns.qsort (fun a b => a < b) do t := (t.add n).2
  return t

def kindNo : Symtab.Kind → Nat | .func => 0 | .cls => 1 | .module => 2 | .annotation => 3 | .bound => 4 | .alias => 5 | .params => 6

def enter (nm : String) (scope : Scope) (kind : Symtab.Kind) (p : Sp) (line : Nat) : GM Unit := do
  let st ← get
  let ix ← if scope == .module then pure 0 else match st.find[(kindNo kind, p.l)]? with
    | some i => pure i
    | none => throw s!"unknown symbol table entry for '{nm}'"
  let s := st.stes[ix]!
  let mut cells := sorted s sCell Symtab.dCompCell
  if s.needsClass then cells := (cells.add "__class__").2
  if s.needsClassdict then cells := (cells.add "__classdict__").2
  let frees := sorted s sFree Symtab.dFreeClass
  let vars := s.params.foldl (fun (t : Names) n => (t.add n).2) {}
  let priv := if scope == .module then none else st.u.priv
  let mut qual := nm
  if scope != .module && !st.up.isEmpty then
    let parent := st.u
    let parent? := if parent.scope == .params then (if st.up.length == 1 then none else st.up.head?) else some parent
    if let some q := parent? then
      let force := (scope == .func || scope == .asyncFunc || scope == .cls) &&
        scopeOf st.stes[q.ste]! (Symtab.mangleWith q.priv nm) == sGlobalExp
      if !force then
        qual := q.qual ++ (if q.scope == .func || q.scope == .asyncFunc || q.scope == .lambda then ".<locals>." else ".") ++ nm
  let u : Unit' := { scope, ste := ix, name := nm, qual, priv, vars, cells, frees, first := line, nparams := s.params.size }
  modify fun st => { st with up := if scope == .module then [] else st.u :: st.up, u }
  op { l := if scope == .module then 0 else line, el := line, c := 0, ec := 0 } RESUME

def isTop : GM Bool := do
  let s ← get
  return s.topAwait && s.stes[s.u.ste]!.kind == .module

/-- Finish the current scope: its code object is stored under the number of its table, which is returned with
the free variables. -/
def leave (addNone : Bool) : GM (Nat × Array String) := do
  if addNone then const noLoc .none_
  op noLoc RETURN_VALUE
  let u ← getU
  let s ← ste
  let mut flags := 0
  if s.kind.isFn then
    flags := 3
    if s.nested then flags := flags + 16
    if s.gen && !s.coro then flags := flags + 32
    if !s.gen && s.coro then flags := flags + 128
    if s.gen && s.coro then flags := flags + 512
    if s.varargs then flags := flags + 4
    if s.varkw then flags := flags + 8
  if (← isTop) && s.coro && !s.gen then flags := flags + 128
  let m : Meta := {
    name := u.name, qual := u.qual, argc := u.argc, posonly := u.posonly, kwonly := u.kwonly, flags := flags, first := u.first
    vars := u.vars, cells := u.cells, frees := u.frees, hidden := u.hidden, names := u.names.arr, consts := u.consts
    nparams := u.nparams }
  let c ← match assemble m u.ins u.labels with
    | .ok c => pure c
    | .error e => throw e
  modify fun st => match st.up with
    | v :: r => { st with out := st.out.set! u.ste (some c), u := v, up := r }
    | [] => { st with out := st.out.set! u.ste (some c) }
  return (u.ste, u.frees.arr)

def closure (l : Loc) (co : Nat × Array String) (flags : Nat) : GM Unit := do
  let (i, frees) := co
  let mut flags := flags
  if !frees.isEmpty then
    for n in frees do
      let u ← getU
      if u.scope == .cls && (n == "__class__" || n == "__classdict__") || scopeOf (← ste) n == sCell then cellOp l LOAD_CLOSURE n
      else freeOp l LOAD_CLOSURE n
    flags := flags ||| 8
    op l BUILD_TUPLE frees.size
  const l (.code i)
  op l MAKE_FUNCTION flags

-- ============================================================
-- Blocks
-- ============================================================

def push (l : Loc) (kind : FbKind) (block : Nat := 0) (exit : Nat := 0) : GM Unit := do
  if (← getU).fb.length ≥ 20 then throw "too many statically nested blocks"
  modU fun u => { u with fb := { kind, block, loc := l, exit } :: u.fb }
def pop : GM Unit := modU fun u => { u with fb := u.fb.tail }

def exitNones (l : Loc) : GM Unit := do
  for _ in [0:3] do const l .none_
  op l CALL 2
def yieldFrom (l : Loc) (await : Bool) : GM Unit := do
  let send ← label
  let fail ← label
  let exit ← label
  use send
  op l SEND exit
  op l SETUP_FINALLY fail
  op l YIELD_VALUE
  op noLoc POP_BLOCK
  op l RESUME (if await then 3 else 2)
  op l JUMP_NO_INTERRUPT send
  use fail
  op l CLEANUP_THROW
  use exit
  op l END_SEND
def reraise (l : Loc) : GM Unit := do
  op l COPY 3
  op l POP_EXCEPT
  op l RERAISE 1
def unset (l : Loc) (n : String) : GM Unit := do
  const l .none_
  name l n .store
  name l n .del
def addYield (l : Loc) : GM Unit := do
  let s ← ste
  if s.gen && s.coro then op l CALL_INTRINSIC_1 4
  op l YIELD_VALUE
  op l RESUME 1
def wrapStopIter : GM Unit := do
  let h ← label
  modU fun u => { u with ins := #[{ op := SETUP_CLEANUP, arg := h }] ++ u.ins, labels := u.labels.map fun x => if x ≥ 0 then x + 1 else x }
  const noLoc .none_
  op noLoc RETURN_VALUE
  use h
  op noLoc CALL_INTRINSIC_1 3
  op noLoc RERAISE 1

def binNo : BinOp → Nat
  | .add => 0 | .bitAnd => 1 | .floorDiv => 2 | .lShift => 3 | .matMult => 4 | .mult => 5 | .mod => 6 | .bitOr => 7 | .pow => 8 | .rShift => 9
  | .sub => 10 | .div => 11 | .bitXor => 12
def cmp (l : Loc) (c : CmpOp) : GM Unit :=
  match c with
  | .is_ => op l IS_OP 0
  | .isNot => op l IS_OP 1
  | .in_ => op l CONTAINS_OP 0
  | .notIn => op l CONTAINS_OP 1
  | .lt => op l COMPARE_OP (0 * 16 + 2)
  | .ltE => op l COMPARE_OP (1 * 16 + 10)
  | .eq => op l COMPARE_OP (2 * 16 + 8)
  | .notEq => op l COMPARE_OP (3 * 16 + 7)
  | .gt => op l COMPARE_OP (4 * 16 + 4)
  | .gtE => op l COMPARE_OP (5 * 16 + 12)

partial def konst : Constant → K
  | .none_ => .none_
  | .true_ => .bool true
  | .false_ => .bool false
  | .ellipsis => .ellipsis
  | .int n => .int n
  | .float_ f => .float (rawBits f)
  | .imaginary f => .complex 0 (rawBits f)
  | .complex a b => .complex (rawBits a) (rawBits b)
  | .tuple cs => .tuple (cs.map konst)
  | .frozenset cs => .fset (cs.map konst)
  | .string s _ => .str s
  | .bytes b => .bytes b

def const? : Expr → Option K | .constant c _ => some (konst c) | _ => none
def isStar (e : Expr) : Bool := e matches .starred ..

/-- `update_start_location_to_match_attr` -/
def attrLoc (l : Loc) (n : String) (p : Sp) : Loc := Id.run do
  let el : Int := p.el
  if l.l == el then return l
  let len : Int := n.length
  let (c, ec) := if len ≤ p.ec then ((p.ec : Int) - len, l.ec) else (-1, -1)
  let l := { l with l := el, c, ec, el := max el l.el }
  return if l.l == l.el then { l with ec := max l.c l.ec } else l

def isAttrOrConst (e : Expr) : Bool := e matches .constant .. | .attribute ..

def moduleSte : GM Ste := return (← get).stes[0]!

/-- `can_optimize_super_call` -/
def superCall (o : Expr) (attr : String) : GM (Option (List Expr)) := do
  let .call (.name "super" _) as_ [] _ := o | return none
  if attr == "__class__" then return none
  if scopeOf (← ste) "super" != sGlobalImp then return none
  if scopeOf (← moduleSte) "super" != 0 then return none
  match as_ with
  | [a, b] => return if isStar a || isStar b then none else some as_
  | [] =>
    let u ← getU
    if u.argc == 0 && u.posonly == 0 then return none
    return if u.scope != .cls && scopeOf (← ste) "__class__" == sFree then some [] else none
  | _ => return none

def failPop (n : Nat) : GM Nat := do
  while (← get).failPop.size < n + 1 do
    let l ← label
    modify fun s => { s with failPop := s.failPop.push l }
  return (← get).failPop[n]!
def toFail (l : Loc) (o : Nat) : GM Unit := do
  let s ← get
  op l o (← failPop (s.onTop + s.stores.size))
def resetFail (l : Loc) : GM Unit := do
  let f := (← get).failPop
  if f.isEmpty then return
  for i in [0:f.size - 1] do
    use f[f.size - 1 - i]!
    op l POP_TOP
  use f[0]!
  modify ({ · with failPop := #[] })
def rotate (l : Loc) (n : Nat) : GM Unit := do
  for i in [0:n - 1] do op l SWAP (n - i)
def storeName (l : Loc) (n : Option String) : GM Unit := do
  let some n := n | op l POP_TOP
  let s ← get
  if s.stores.contains n then throw s!"multiple assignments to name '{n}' in pattern"
  rotate l (s.onTop + s.stores.size + 1)
  modify fun s => { s with stores := s.stores.push n }
def isWild (q : MatchPattern) : Bool := q matches .matchAs none none _

mutual
partial def exprs (es : List Expr) (cx : Ctx := .load) : GM Unit := es.forM (expr · cx)

partial def jumpIf (l : Loc) (e : Expr) (next : Nat) (cond : Bool) : GM Unit := do
  match e with
  | .unaryOp .not_ a _ => jumpIf l a next !cond
  | .boolOp o es _ =>
    let cond2 := o matches .or_
    let next2 ← if cond2 != cond then label else pure next
    for e in es.dropLast do jumpIf l e next2 cond2
    if let some e := es.getLast? then jumpIf l e next cond
    if next2 != next then use next2
  | .ifExp c a b _ =>
    let end_ ← label
    let next2 ← label
    jumpIf l c next2 false
    jumpIf l a next cond
    op noLoc JUMP end_
    use next2
    jumpIf l b next cond
    use end_
  | .compare a r@(_ :: _ :: _) p =>
    let q := loc p
    let cleanup ← label
    expr a
    for (c, x) in r.dropLast do
      expr x
      op q SWAP 2
      op q COPY 2
      cmp q c
      op q POP_JUMP_IF_FALSE cleanup
    if let some (c, x) := r.getLast? then
      expr x
      cmp q c
    op q (if cond then POP_JUMP_IF_TRUE else POP_JUMP_IF_FALSE) next
    let end_ ← label
    op noLoc JUMP end_
    use cleanup
    op q POP_TOP
    if !cond then op noLoc JUMP next
    use end_
  | _ =>
    expr e
    op (loc e.p) (if cond then POP_JUMP_IF_TRUE else POP_JUMP_IF_FALSE) next

partial def starunpack (l : Loc) (es : List Expr) (pushed build add extend : Nat) (tuple : Bool) : GM Unit := do
  let n := es.length
  if n > 2 then
    if let some ks := es.mapM const? then
      if tuple && pushed == 0 then const l (.tuple ks)
      else
        op l build pushed
        const l (if add == SET_ADD then .fset (dedup ks) else .tuple ks)
        op l extend 1
        if tuple then op l CALL_INTRINSIC_1 6
      return
  let big := n + pushed > 30
  if !big && !es.any isStar then
    exprs es
    op l (if tuple then BUILD_TUPLE else build) (n + pushed)
    return
  let mut built := false
  if big then
    op l build pushed
    built := true
  let mut i := 0
  for e in es do
    match e with
    | .starred x _ =>
      if !built then
        op l build (i + pushed)
        built := true
      expr x
      op l extend 1
    | e =>
      expr e
      if built then op l add 1
    i := i + 1
  if tuple then op l CALL_INTRINSIC_1 6
/-- Items of a set: `1`, `1.0` and `True` count once. -/
partial def dedup (ks : List K) : List K := (ks.foldl (fun (acc : Array K) k => if acc.any (same k) then acc else acc.push k) #[]).toList
partial def same (a b : K) : Bool :=
  let num : K → Option (Float × Float × Option Int)
    | .int n => some (Float.ofInt n, 0, some n) | .bool b => some (if b then 1 else 0, 0, some (if b then 1 else 0))
    | .float x => some (Float.ofBits x, 0, none) | .complex x y => some (Float.ofBits x, Float.ofBits y, none) | _ => none
  match a, b with
  | .tuple xs, .tuple ys => xs.length == ys.length && (xs.zip ys).all fun (x, y) => same x y
  | _, _ => match num a, num b with
    | some (_, _, some x), some (_, _, some y) => x == y
    | some (x, y, _), some (u, v, _) => x == u && y == v
    | _, _ => a == b

partial def unpack (l : Loc) (es : List Expr) : GM Unit := do
  match es.findIdx? isStar with
  | some i => op l UNPACK_EX (i + (es.length - i - 1) * 256)
  | none => op l UNPACK_SEQUENCE es.length
  for e in es do expr (match e with | .starred x _ => x | e => e) .store

partial def subdict (l : Loc) (ps : List (Expr × Expr)) : GM Unit := do
  let n := ps.length
  let big := n * 2 > 30
  if n > 1 && !big then
    if let some ks := ps.mapM fun (k, _) => const? k then
      for (_, v) in ps do expr v
      const l (.tuple ks)
      op l BUILD_CONST_KEY_MAP n
      return
  if big then op l BUILD_MAP 0
  for (k, v) in ps do
    expr k
    expr v
    if big then op l MAP_ADD 1
  if !big then op l BUILD_MAP n

partial def dict (l : Loc) (ps : List (Option Expr × Expr)) : GM Unit := do
  let mut have_ := false
  let mut els : Array (Expr × Expr) := #[]
  for (k, v) in ps do
    match k with
    | none =>
      if !els.isEmpty then
        subdict l els.toList
        if have_ then op l DICT_UPDATE 1
        have_ := true
        els := #[]
      if !have_ then
        op l BUILD_MAP 0
        have_ := true
      expr v
      op l DICT_UPDATE 1
    | some k =>
      if els.size * 2 > 30 then
        subdict l (els.push (k, v)).toList
        if have_ then op l DICT_UPDATE 1
        have_ := true
        els := #[]
      else els := els.push (k, v)
  if !els.isEmpty then
    subdict l els.toList
    if have_ then op l DICT_UPDATE 1
    have_ := true
  if !have_ then op l BUILD_MAP 0

partial def subkwargs (l : Loc) (ks : List (String × Expr)) : GM Unit := do
  let n := ks.length
  let big := n * 2 > 30
  if n > 1 && !big then
    for (_, v) in ks do expr v
    const l (.tuple (ks.map fun (k, _) => .str k))
    op l BUILD_CONST_KEY_MAP n
    return
  if big then op noLoc BUILD_MAP 0
  for (k, v) in ks do
    const l (.str k)
    expr v
    if big then op noLoc MAP_ADD 1
  if !big then op l BUILD_MAP n

partial def kwNames (l : Loc) (ks : List CallKeyword) : GM Unit := do
  op l KW_NAMES (← addConst (.tuple (ks.map fun k => .str (k.name.getD ""))))

/-- Arguments and call; `n` arguments are already on the stack. -/
partial def callHelper (l : Loc) (n : Nat) (as_ : List Expr) (ks : List CallKeyword) : GM Unit := do
  if as_.length + ks.length * 2 ≤ 30 && !as_.any isStar && ks.all (·.name.isSome) then
    exprs as_
    if !ks.isEmpty then
      for k in ks do expr k.value
      kwNames l ks
    op l CALL (n + as_.length + ks.length)
    return
  match n, as_ with
  | 0, [.starred x _] => expr x
  | _, _ => starunpack l as_ n BUILD_LIST LIST_APPEND LIST_EXTEND true
  if !ks.isEmpty then
    let mut have_ := false
    let mut seen := #[]
    for k in ks do
      match k.name with
      | none =>
        if !seen.isEmpty then
          subkwargs l seen.toList
          if have_ then op l DICT_MERGE 1
          have_ := true
          seen := #[]
        if !have_ then
          op l BUILD_MAP 0
          have_ := true
        expr k.value
        op l DICT_MERGE 1
      | some m => seen := seen.push (m, k.value)
    if !seen.isEmpty then
      subkwargs l seen.toList
      if have_ then op l DICT_MERGE 1
  op l CALL_FUNCTION_EX (if ks.isEmpty then 0 else 1)

partial def superArgs (o : Expr) (as_ : List Expr) : GM Unit := do
  let .call f _ _ p := o | return
  name (loc f.p) "super" .load
  match as_ with
  | [] =>
    name (loc p) "__class__" .load
    let some v := (← getU).vars.arr[0]? | throw "super(): no arguments"
    name (loc p) v .load
  | _ => exprs as_

partial def call (f : Expr) (as_ : List Expr) (ks : List CallKeyword) (p : Sp) : GM Unit := do
  if let .attribute o n fp := f then
    let imported ← match o with
      | .name m _ => do pure <| has ((← moduleSte).syms[m]?.getD 0) Symtab.dImport
      | _ => pure false
    if !imported && as_.length + ks.length + (if ks.isEmpty then 0 else 1) < 30 && !as_.any isStar && ks.all (·.name.isSome) then
      let l := loc fp
      let l' := attrLoc l n fp
      match ← superCall o n with
      | some sup =>
        superArgs o sup
        nameOp l (if sup.isEmpty then LOAD_ZERO_SUPER_METHOD else LOAD_SUPER_METHOD) n
        op l' NOP
      | none =>
        expr o
        nameOp l' LOAD_METHOD n
      exprs as_
      if !ks.isEmpty then
        for k in ks do expr k.value
        kwNames l' ks
      op (attrLoc (loc p) n fp) CALL (as_.length + ks.length)
      return
  op (loc f.p) PUSH_NULL
  expr f
  callHelper (loc p) 0 as_ ks

partial def slice (a b c : Option Expr) (l : Loc) : GM Nat := do
  for x in [a, b] do match x with | some x => expr x | none => const l .none_
  match c with
  | some x =>
    expr x
    return 3
  | none => return 2

partial def expr (e : Expr) (cx : Ctx := .load) : GM Unit := do
  let l := loc e.p
  match e with
  | .namedExpr t v _ =>
    expr v
    op l COPY 1
    expr t .store
  | .boolOp o es _ =>
    let end_ ← label
    for e in es.dropLast do
      expr e
      op l COPY 1
      op l (if o matches .and_ then POP_JUMP_IF_FALSE else POP_JUMP_IF_TRUE) end_
      op l POP_TOP
    if let some e := es.getLast? then expr e
    use end_
  | .binOp a o b _ =>
    expr a
    expr b
    op l BINARY_OP (binNo o)
  | .unaryOp o a _ =>
    expr a
    match o with
    | .uAdd => op l CALL_INTRINSIC_1 5
    | .invert => op l UNARY_INVERT
    | .not_ => op l UNARY_NOT
    | .uSub => op l UNARY_NEGATIVE
  | .lambda_ a b p =>
    let flags ← defaults l a
    enter "<lambda>" .lambda .func p (p.l % Fold.tagBase)
    discard <| addConst .none_
    counts a
    expr b
    let co ← if (← ste).gen then leave false else do
      op (loc b.p) RETURN_VALUE
      leave true
    closure l co flags
  | .ifExp c a b _ =>
    let end_ ← label
    let next ← label
    jumpIf l c next false
    expr a
    op noLoc JUMP end_
    use next
    expr b
    use end_
  | .dict ps _ => dict l ps
  | .set_ es _ => starunpack l es 0 BUILD_SET SET_ADD SET_UPDATE false
  | .generatorExp x gs p => comp 4 "<genexpr>" gs x none p
  | .listComp x gs p => comp 1 "<listcomp>" gs x none p
  | .setComp x gs p => comp 2 "<setcomp>" gs x none p
  | .dictComp k v gs p => comp 3 "<dictcomp>" gs k (some v) p
  | .yield_ v _ =>
    match v with | some v => expr v | none => const l .none_
    addYield l
  | .yieldFrom v _ =>
    expr v
    op l GET_YIELD_FROM_ITER
    const l .none_
    yieldFrom l false
  | .await_ v _ =>
    expr v
    op l GET_AWAITABLE 0
    const l .none_
    yieldFrom l true
  | .compare a r _ =>
    expr a
    match r with
    | [(c, x)] =>
      expr x
      cmp l c
    | r =>
      let cleanup ← label
      for (c, x) in r.dropLast do
        expr x
        op l SWAP 2
        op l COPY 2
        cmp l c
        op l COPY 1
        op l POP_JUMP_IF_FALSE cleanup
        op l POP_TOP
      if let some (c, x) := r.getLast? then
        expr x
        cmp l c
      let end_ ← label
      op noLoc JUMP end_
      use cleanup
      op l SWAP 2
      op l POP_TOP
      use end_
  | .call f as_ ks p => call f as_ ks p
  | .constant c _ => const l (konst c)
  | .fstring es _ =>
    if es.length > 30 then
      const l (.str "")
      nameOp l LOAD_METHOD "join"
      op l BUILD_LIST 0
      for e in es do
        expr e
        op l LIST_APPEND 1
      op l CALL 1
    else
      exprs es
      if es.length != 1 then op l BUILD_STRING es.length
  | .formattedValue v c s _ =>
    expr v
    let k := match c with | some 's' => 1 | some 'r' => 2 | some 'a' => 3 | _ => 0
    if let some s := s then expr s
    op l FORMAT_VALUE (if s.isSome then k + 4 else k)
  | .attribute o n p =>
    if cx == .load then
      if let some sup ← superCall o n then
        superArgs o sup
        nameOp l (if sup.isEmpty then LOAD_ZERO_SUPER_ATTR else LOAD_SUPER_ATTR) n
        op (attrLoc l n p) NOP
        return
    expr o
    nameOp (attrLoc l n p) (match cx with | .load => LOAD_ATTR | .store => STORE_ATTR | .del => DELETE_ATTR) n
  | .subscript o i _ =>
    expr o
    match i, cx with
    | .slice a b none q, .load =>
      discard <| slice a b none (loc q)
      op l BINARY_SLICE
    | .slice a b none q, .store =>
      discard <| slice a b none (loc q)
      op l STORE_SLICE
    | i, _ =>
      expr i
      op l (match cx with | .load => BINARY_SUBSCR | .store => STORE_SUBSCR | .del => DELETE_SUBSCR)
  | .starred .. => throw (if cx == .store then "starred assignment target must be in a list or tuple" else "can't use starred expression here")
  | .slice a b c _ => op l BUILD_SLICE (← slice a b c l)
  | .name n _ => name l n cx
  | .list_ es _ => match cx with
    | .store => unpack l es
    | .load => starunpack l es 0 BUILD_LIST LIST_APPEND LIST_EXTEND false
    | .del => exprs es .del
  | .tuple es _ => match cx with
    | .store => unpack l es
    | .load => starunpack l es 0 BUILD_LIST LIST_APPEND LIST_EXTEND true
    | .del => exprs es .del

partial def counts (a : Arguments) : GM Unit :=
  modU ({ · with argc := a.args.length, posonly := a.posOnlyArgs.length, kwonly := a.kwOnlyArgs.length })

partial def defaults (l : Loc) (a : Arguments) : GM Nat := do
  let mut flags := 0
  if !a.defaults.isEmpty then
    exprs a.defaults
    op l BUILD_TUPLE a.defaults.length
    flags := 1
  let ks := (a.kwOnlyArgs.zip a.kwDefaults).filterMap fun (x, d) => d.map (x.name, ·)
  if !ks.isEmpty then
    let mut ns := #[]
    for (n, d) in ks do
      ns := ns.push (K.str (← mangle n))
      expr d
    const l (.tuple ns.toList)
    op l BUILD_CONST_KEY_MAP ks.length
    flags := flags + 2
  return flags

partial def generator (l : Loc) (gs : List Comprehension) (depth : Nat) (x : Expr) (v : Option Expr) (kind : Nat) (first onStack : Bool) : GM Unit := do
  let g :: rest := gs | return
  let start ← label
  let element (depth : Nat) : GM Loc := do
    let xl := loc x.p
    if !rest.isEmpty then
      generator l rest depth x v kind false false
      return xl
    expr x
    match kind, v with
    | 4, _ =>
      addYield xl
      op xl POP_TOP
      return xl
    | 1, _ =>
      op xl LIST_APPEND (depth + 1)
      return xl
    | 2, _ =>
      op xl SET_ADD (depth + 1)
      return xl
    | _, some v =>
      expr v
      let vl := loc v.p
      let xl := { xl with el := vl.el, ec := vl.ec }
      op xl MAP_ADD (depth + 1)
      return xl
    | _, none => throw "dict comprehension without a value"
  if g.isAsync then
    let except ← label
    let ifc ← label
    if !onStack then
      if first then
        modU ({ · with argc := 1 })
        op l LOAD_FAST 0
      else
        expr g.iter
        op (loc g.iter.p) GET_AITER
    use start
    push l .asyncComp start
    op l SETUP_FINALLY except
    op l GET_ANEXT
    const l .none_
    yieldFrom l true
    op l POP_BLOCK
    expr g.target .store
    for c in g.ifs do jumpIf l c ifc false
    let xl ← element (depth + 1)
    use ifc
    op xl JUMP start
    pop
    use except
    op l END_ASYNC_FOR
  else
    let ifc ← label
    let anchor ← label
    let mut loop := true
    if !onStack then
      if first then
        modU ({ · with argc := 1 })
        op l LOAD_FAST 0
      else
        match g.iter with
        | .list_ [e] _ | .tuple [e] _ =>
          if !isStar e then
            expr e
            loop := false
        | _ => pure ()
        if loop then
          expr g.iter
          op (loc g.iter.p) GET_ITER
    if loop then
      use start
      op (loc g.iter.p) FOR_ITER anchor
    expr g.target .store
    for c in g.ifs do jumpIf l c ifc false
    let xl ← element (if loop then depth + 1 else depth)
    use ifc
    if loop then
      op xl JUMP start
      use anchor
      op noLoc END_FOR

partial def compIter (g : Comprehension) : GM Unit := do
  expr g.iter
  op (loc g.iter.p) (if g.isAsync then GET_AITER else GET_ITER)

partial def comp (kind : Nat) (nm : String) (gs : List Comprehension) (x : Expr) (v : Option Expr) (p : Sp) : GM Unit := do
  let l := loc p
  let some g := gs.head? | throw "empty comprehension"
  let st ← get
  let some ix := st.find[(0, p.l)]? | throw "unknown symbol table entry for a comprehension"
  let entry := st.stes[ix]!
  let build := if kind == 1 then BUILD_LIST else if kind == 2 then BUILD_SET else BUILD_MAP
  if !entry.inlined then
    let top ← isTop
    enter nm .comp .func p (p.l % Fold.tagBase)
    if kind != 4 then op l build
    generator l gs 0 x v kind true false
    if kind != 4 then op l RETURN_VALUE else wrapStopIter
    let co ← leave true
    if top && entry.coro then modify fun s => { s with stes := s.stes.modify s.u.ste ({ · with coro := true }) }
    closure l co 0
    compIter g
    op l CALL 0
    if entry.coro && kind != 4 then
      op l GET_AWAITABLE 0
      const l .none_
      yieldFrom l true
    return
  compIter g
  -- the variables of the comprehension take the place of those of the same name
  let u ← getU
  let outer := st.stes[u.ste]!
  let inCls := outer.kind == .cls && u.inlined == 0
  modU fun u => { u with inlined := u.inlined + 1 }
  let mut temp : Array (String × Nat) := #[]
  let mut pushed : Array String := #[]
  let mut fast : Array String := #[]
  for n in entry.order do
    let f := entry.syms[n]!
    let sc := scopeBits f
    let out := outer.syms[n]?.getD 0
    let osc := scopeBits out
    if (sc != osc && sc != sFree && !(sc == sCell && osc == sFree)) || inCls then
      modify fun s => { s with stes := s.stes.modify u.ste fun t => { t with syms := t.syms.insert n f, order := if t.syms.contains n then t.order else t.order.push n } }
      temp := temp.push (n, out)
    if (has f Symtab.dLocal && !has f Symtab.dNonlocal) || inCls then
      if !outer.kind.isFn && (← getU).hidden[n]? != some true then
        modU fun u => { u with hidden := u.hidden.insert n true }
        fast := fast.push n
      varOp l LOAD_FAST_AND_CLEAR (← mangle n)
      if sc == sCell then
        if osc == sFree then freeOp l MAKE_CELL (← mangle n) else cellOp l MAKE_CELL (← mangle n)
      pushed := pushed.push n
  let mut cleanup := 0
  let mut end_ := 0
  if !pushed.isEmpty then
    op l SWAP (pushed.size + 1)
    cleanup ← label
    end_ ← label
    op l SETUP_FINALLY cleanup
  op l build
  op l SWAP 2
  generator l gs 0 x v kind true true
  modU fun u => { u with inlined := u.inlined - 1 }
  for (n, o) in temp do modify fun s => { s with stes := s.stes.modify u.ste fun t => { t with syms := t.syms.insert n o } }
  if !pushed.isEmpty then
    let ps := pushed
    let restore : GM Unit := do
      op l SWAP (ps.size + 1)
      for n in ps.reverse do varOp l STORE_FAST_MAYBE_NULL (← mangle n)
    op noLoc POP_BLOCK
    op noLoc JUMP end_
    use cleanup
    op noLoc SWAP 2
    op noLoc POP_TOP
    restore
    op noLoc RERAISE 0
    use end_
    restore
  for n in fast do modU fun u => { u with hidden := u.hidden.insert n false }
end

-- ============================================================
-- Patterns
-- ============================================================

partial def pattern (q : MatchPattern) : GM Unit := do
  let l := loc q.p
  let top (f : Nat → Nat) : GM Unit := modify fun s => { s with onTop := f s.onTop }
  let sub (q : MatchPattern) : GM Unit := do
    let old := (← get).irrefutable
    modify ({ · with irrefutable := true })
    pattern q
    modify ({ · with irrefutable := old })
  match q with
  | .matchValue e _ =>
    if !isAttrOrConst e then throw "patterns may only match literals and attribute lookups"
    expr e
    cmp l .eq
    toFail l POP_JUMP_IF_FALSE
  | .matchSingleton c _ =>
    const l (konst c)
    cmp l .is_
    toFail l POP_JUMP_IF_FALSE
  | .matchStar n _ => storeName l n
  | .matchAs none n _ =>
    if !(← get).irrefutable then throw "pattern makes remaining patterns unreachable"
    storeName l n
  | .matchAs (some q) n _ =>
    top (· + 1)
    op l COPY 1
    pattern q
    top (· - 1)
    storeName l n
  | .matchSequence ps _ =>
    let size := ps.length
    let star := ps.findIdx? (· matches .matchStar ..)
    let starWild := ps.any (· matches .matchStar none _)
    let onlyWild := ps.all fun q => isWild q || q matches .matchStar none _
    top (· + 1)
    op l MATCH_SEQUENCE
    toFail l POP_JUMP_IF_FALSE
    if star.isNone then
      op l GET_LEN
      const l (.int size)
      cmp l .eq
      toFail l POP_JUMP_IF_FALSE
    else if size > 1 then
      op l GET_LEN
      const l (.int (size - 1))
      cmp l .gtE
      toFail l POP_JUMP_IF_FALSE
    top (· - 1)
    if onlyWild then op l POP_TOP
    else if starWild then
      let k := star.getD 0
      top (· + 1)
      let mut i := 0
      for q in ps do
        if !isWild q && i != k then
          op l COPY 1
          if i < k then const l (.int i)
          else
            op l GET_LEN
            const l (.int (size - i))
            op l BINARY_OP (binNo .sub)
          op l BINARY_SUBSCR
          sub q
        i := i + 1
      top (· - 1)
      op l POP_TOP
    else
      match star with
      | some i => op l UNPACK_EX (i + (size - i - 1) * 256)
      | none => op l UNPACK_SEQUENCE size
      top (· + size)
      for q in ps do
        top (· - 1)
        sub q
  | .matchMapping ks ps rest _ =>
    let size := ks.length
    top (· + 1)
    op l MATCH_MAPPING
    toFail l POP_JUMP_IF_FALSE
    if size == 0 && rest.isNone then
      top (· - 1)
      op l POP_TOP
      return
    if size > 0 then
      op l GET_LEN
      const l (.int size)
      cmp l .gtE
      toFail l POP_JUMP_IF_FALSE
    exprs ks
    op l BUILD_TUPLE size
    op l MATCH_KEYS
    top (· + 2)
    op l COPY 1
    const l .none_
    op l IS_OP 1
    toFail l POP_JUMP_IF_FALSE
    op l UNPACK_SEQUENCE size
    top (· + size - 1)
    for q in ps do
      top (· - 1)
      sub q
    top (· - 2)
    match rest with
    | some n =>
      op l BUILD_MAP 0
      op l SWAP 3
      op l DICT_UPDATE 2
      op l UNPACK_SEQUENCE size
      for i in [0:size] do
        op l COPY (1 + size - i)
        op l SWAP 2
        op l DELETE_SUBSCR
      storeName l (some n)
    | none =>
      op l POP_TOP
      op l POP_TOP
  | .matchClass c ps ns ks _ =>
    expr c
    const l (.tuple (ns.map .str))
    op l MATCH_CLASS ps.length
    op l COPY 1
    const l .none_
    op l IS_OP 1
    top (· + 1)
    toFail l POP_JUMP_IF_FALSE
    let n := ps.length + ks.length
    op l UNPACK_SEQUENCE n
    top (· + n - 1)
    for q in ps ++ ks do
      top (· - 1)
      if isWild q then op l POP_TOP else sub q
  | .matchOr ps _ =>
    let end_ ← label
    let old ← get
    let mut control : Array String := #[]
    let mut i := 0
    for q in ps do
      let last := i + 1 == ps.length
      modify ({ · with stores := #[], irrefutable := last && old.irrefutable, failPop := #[], onTop := 0 })
      let ql := loc q.p
      op ql COPY 1
      pattern q
      let mut stores := (← get).stores
      if i == 0 then control := stores
      else if stores.size != control.size then throw "alternative patterns bind different names"
      else
        for d in [0:control.size] do
          let ic := control.size - 1 - d
          let some is_ := stores.idxOf? control[ic]! | throw "alternative patterns bind different names"
          if ic != is_ then
            let rot := stores.extract 0 (is_ + 1)
            let left := stores.extract (is_ + 1) stores.size
            stores := left.extract 0 (ic - is_) ++ rot ++ left.extract (ic - is_) left.size
            for _ in [0:is_ + 1] do rotate ql (ic + 1)
      op ql JUMP end_
      resetFail ql
      i := i + 1
    modify ({ · with stores := old.stores, irrefutable := old.irrefutable, failPop := old.failPop, onTop := old.onTop })
    op l POP_TOP
    toFail l JUMP
    use end_
    let s ← get
    let nrots := control.size + 1 + s.onTop + s.stores.size
    for n in control do
      rotate l nrots
      if (← get).stores.contains n then throw s!"multiple assignments to name '{n}' in pattern"
      modify fun s => { s with stores := s.stores.push n }
    op l POP_TOP

-- ============================================================
-- Statements
-- ============================================================

/-- `_PyAST_GetDocString` -/
def docOf : List Stmt → Option String
  | .expr (.constant (.string s _) _) _ :: _ => some s
  | _ => none

mutual
/-- Leave a block; returns the location for what follows. -/
partial def unwind (l : Loc) (f : Fb) (keep : Bool) : GM Loc := do
  let sw (l : Loc) : GM Unit := do if keep then op l SWAP 2
  match f.kind with
  | .whileLoop | .excHandler | .groupHandler | .asyncComp | .stopIter => return l
  | .forLoop | .popValue =>
    sw l
    op l POP_TOP
    return l
  | .tryExcept =>
    op l POP_BLOCK
    return l
  | .finallyTry b =>
    op l POP_BLOCK
    if keep then push l .popValue
    stmts b
    if keep then pop
    return noLoc
  | .finallyEnd =>
    sw l
    op l POP_TOP
    sw l
    op l POP_BLOCK
    op l POP_EXCEPT
    return l
  | .with_ | .asyncWith =>
    let l := f.loc
    op l POP_BLOCK
    sw l
    exitNones l
    if f.kind matches .asyncWith then
      op l GET_AWAITABLE 2
      const l .none_
      yieldFrom l true
    op l POP_TOP
    return noLoc
  | .handler n =>
    if n.isSome then op l POP_BLOCK
    sw l
    op l POP_BLOCK
    op l POP_EXCEPT
    if let some n := n then unset l n
    return l

/-- Leave all blocks, or those inside the innermost loop. -/
partial def unwindAll (l : Loc) (keep toLoop : Bool) : GM (Loc × Option Fb) := do
  let f :: rest := (← getU).fb | return (l, none)
  if f.kind matches .groupHandler then throw "'break', 'continue' and 'return' cannot appear in an except* block"
  if toLoop && f.kind matches .whileLoop | .forLoop then return (l, some f)
  modU ({ · with fb := rest })
  let l ← unwind l f keep
  let r ← unwindAll l keep toLoop
  modU fun u => { u with fb := f :: u.fb }
  return r

partial def stmts (ss : List Stmt) : GM Unit := ss.forM stmt

partial def body (l : Loc) (ss : List Stmt) : GM Unit := do
  let l ← match ss with
    | s :: _ => if (← getU).scope == .module then pure (loc s.p) else pure l
    | [] => pure l
  if Compile.findAnn ss then op l SETUP_ANNOTATIONS
  match ss with
  | .expr e _ :: rest =>
    if (← get).optimize < 2 && (docOf ss).isSome then
      expr e
      name noLoc "__doc__" .store
      stmts rest
    else stmts ss
  | _ => stmts ss

partial def typeParams (tps : List TypeParam) : GM Unit := do
  for t in tps do
    let l := loc t.p
    const l (.str t.name)
    match t.kind, t.bound with
    | 0, some b =>
      enter t.name .params .bound t.p (loc b.p).l.toNat
      expr b
      op l RETURN_VALUE
      closure l (← leave true) 0
      op l CALL_INTRINSIC_2 (if b matches .tuple .. | .constant (.tuple _) _ then 3 else 2)
    | 0, none => op l CALL_INTRINSIC_1 7
    | 1, _ => op l CALL_INTRINSIC_1 9
    | _, _ => op l CALL_INTRINSIC_1 8
    op l COPY 1
    name l t.name .store
  if let some t := tps.head? then op (loc t.p) BUILD_TUPLE tps.length

partial def annotation (l : Loc) (n : String) (a : Option Expr) : GM Nat := do
  let some a := a | return 0
  const l (.str (← mangle n))
  if (← get).annotations then const (loc a.p) (.str (Unparse.expr a))
  else match a with
    | .starred x _ =>
      expr x
      op l UNPACK_SEQUENCE 1
    | a => expr a
  return 2

partial def decorated (ds : List Expr) (x : GM Unit) : GM Unit := do
  exprs ds
  x
  for d in ds.reverse do op (loc d.p) CALL 0

partial def function (f : FunctionDef) (isAsync : Bool) : GM Unit := do
  let l := loc f.p
  let first := match f.decos with | d :: _ => (loc d.p).l.toNat | [] => l.l.toNat
  decorated f.decos do
    let generic := !f.tps.isEmpty
    if generic then op l PUSH_NULL
    let mut flags ← defaults l f.args
    let nargs := (flags &&& 1) + (flags >>> 1)
    if generic then
      if nargs == 2 then op l SWAP 2
      enter s!"<generic parameters of {f.name}>" .params .params f.p first
      -- the arguments with the default values
      for (k, n) in [(1, ".defaults"), (2, ".kwdefaults")] do
        if k == 1 || flags &&& k != 0 then modU fun u => { u with vars := (u.vars.add n).2 }
      modU fun u => { u with nparams := nargs }
      typeParams f.tps
      for i in [0:nargs] do op l LOAD_FAST i
    let a := f.args
    let mut n := 0
    for x in a.args ++ a.posOnlyArgs ++ a.varArg.toList ++ a.kwOnlyArgs ++ a.kwArg.toList do n := n + (← annotation l x.name x.annotation)
    n := n + (← annotation l "return" f.returns)
    if n > 0 then
      op l BUILD_TUPLE n
      flags := flags + 4
    -- the body
    enter f.name (if isAsync then .asyncFunc else .func) .func f.p first
    let doc := if (← get).optimize < 2 then docOf f.body else none
    discard <| addConst (match doc with | some d => .str d | none => .none_)
    counts a
    let start ← label
    use start
    let s ← ste
    let wrap := s.coro || s.gen
    if wrap then push noLoc .stopIter start
    stmts (if doc.isSome then f.body.tail else f.body)
    if wrap then
      wrapStopIter
      pop
    closure l (← leave true) flags
    if generic then
      op l SWAP 2
      op l CALL_INTRINSIC_2 4
      modU ({ · with argc := nargs })
      closure l (← leave false) 0
      if nargs > 0 then op l SWAP (nargs + 1)
      op l CALL nargs
  name l f.name .store

partial def class_ (c : ClassDef) : GM Unit := do
  let l := loc c.p
  let first := match c.decos with | d :: _ => (loc d.p).l.toNat | [] => l.l.toNat
  decorated c.decos do
    let generic := !c.tps.isEmpty
    if generic then
      op l PUSH_NULL
      enter s!"<generic parameters of {c.name}>" .params .params c.p first
      modU ({ · with priv := some c.name })
      typeParams c.tps
      name l ".type_params" .store
    enter c.name .cls .cls c.p first
    let k : Loc := { l := first, el := first, c := 0, ec := 0 }
    modU ({ · with priv := some c.name })
    name k "__name__" .load
    name k "__module__" .store
    const k (.str (← getU).qual)
    name k "__qualname__" .store
    if generic then
      name k ".type_params" .load
      name k "__type_params__" .store
    let s ← ste
    if s.needsClassdict then
      op k LOAD_LOCALS
      cellOp k STORE_DEREF "__classdict__"
    body k c.body
    if s.needsClassdict then
      cellOp noLoc LOAD_CLOSURE "__classdict__"
      name noLoc "__classdictcell__" .store
    if s.needsClass then
      cellOp noLoc LOAD_CLOSURE "__class__"
      op noLoc COPY 1
      name noLoc "__classcell__" .store
    else const noLoc .none_
    op noLoc RETURN_VALUE
    let co ← leave true
    op l PUSH_NULL
    op l LOAD_BUILD_CLASS
    closure l co 0
    const l (.str c.name)
    if generic then
      name l ".type_params" .load
      op l CALL_INTRINSIC_1 10
      name l ".generic_base" .store
      callHelper l 2 (c.bases ++ [.name ".generic_base" c.p]) c.keywords
      closure l (← leave false) 0
      op l CALL 0
    else callHelper l 2 c.bases c.keywords
  name l c.name .store

partial def tryFinally (l : Loc) (fin : List Stmt) (inner : GM Unit) : GM Unit := do
  let start ← label
  let end_ ← label
  let exit ← label
  let cleanup ← label
  op l SETUP_FINALLY end_
  use start
  push l (.finallyTry fin) start end_
  inner
  op noLoc POP_BLOCK
  pop
  stmts fin
  op noLoc JUMP exit
  use end_
  op noLoc SETUP_CLEANUP cleanup
  op noLoc PUSH_EXC_INFO
  push noLoc .finallyEnd end_
  stmts fin
  pop
  op noLoc RERAISE 0
  use cleanup
  reraise noLoc
  use exit

partial def tryExcept (l : Loc) (b : List Stmt) (hs : List ExceptHandler) (e : List Stmt) : GM Unit := do
  let start ← label
  let mut except ← label
  let end_ ← label
  let cleanup ← label
  op l SETUP_FINALLY except
  use start
  push l .tryExcept start
  stmts b
  pop
  op noLoc POP_BLOCK
  stmts e
  op noLoc JUMP end_
  use except
  op noLoc SETUP_CLEANUP cleanup
  op noLoc PUSH_EXC_INFO
  push l .excHandler
  for h in hs do
    let l := loc h.p
    except ← label
    if let some t := h.type_ then
      expr t
      op l CHECK_EXC_MATCH
      op l POP_JUMP_IF_FALSE except
    match h.name with
    | some n =>
      let cend ← label
      let cbody ← label
      name l n .store
      op l SETUP_CLEANUP cend
      use cbody
      push l (.handler (some n)) cbody
      stmts h.body
      pop
      op noLoc POP_BLOCK
      op noLoc POP_BLOCK
      op noLoc POP_EXCEPT
      unset noLoc n
      op noLoc JUMP end_
      use cend
      unset noLoc n
      op noLoc RERAISE 1
    | none =>
      let cbody ← label
      op l POP_TOP
      use cbody
      push l (.handler none) cbody
      stmts h.body
      pop
      op noLoc POP_BLOCK
      op noLoc POP_EXCEPT
      op noLoc JUMP end_
    use except
  pop
  op noLoc RERAISE 0
  use cleanup
  reraise noLoc
  use end_

partial def tryStar (l : Loc) (b : List Stmt) (hs : List ExceptHandler) (e : List Stmt) : GM Unit := do
  let start ← label
  let mut except ← label
  let orelse ← label
  let end_ ← label
  let cleanup ← label
  let reraiseStar ← label
  op l SETUP_FINALLY except
  use start
  push l .tryExcept start
  stmts b
  pop
  op noLoc POP_BLOCK
  op noLoc JUMP orelse
  use except
  op noLoc SETUP_CLEANUP cleanup
  op noLoc PUSH_EXC_INFO
  push l .groupHandler
  let mut i := 0
  for h in hs do
    let l := loc h.p
    except ← label
    let withError ← label
    let noMatch ← label
    if i == 0 then
      op l BUILD_LIST 0
      op l COPY 2
    if let some t := h.type_ then
      expr t
      op l CHECK_EG_MATCH
      op l COPY 1
      op l POP_JUMP_IF_NONE noMatch
    let cend ← label
    let cbody ← label
    match h.name with
    | some n => name l n .store
    | none => op l POP_TOP
    op l SETUP_CLEANUP cend
    use cbody
    push l (.handler h.name) cbody
    stmts h.body
    pop
    op noLoc POP_BLOCK
    h.name.forM (unset noLoc)
    op noLoc JUMP except
    use cend
    h.name.forM (unset noLoc)
    op noLoc LIST_APPEND 3
    op noLoc POP_TOP
    op noLoc JUMP withError
    use except
    op noLoc NOP
    op noLoc JUMP withError
    use noMatch
    op l POP_TOP
    use withError
    if i + 1 == hs.length then
      op noLoc LIST_APPEND 1
      op noLoc JUMP reraiseStar
    i := i + 1
  pop
  let rr ← label
  use reraiseStar
  op noLoc CALL_INTRINSIC_2 1
  op noLoc COPY 1
  op noLoc POP_JUMP_IF_NOT_NONE rr
  op noLoc POP_TOP
  op noLoc POP_BLOCK
  op noLoc POP_EXCEPT
  op noLoc JUMP end_
  use rr
  op noLoc POP_BLOCK
  op noLoc SWAP 2
  op noLoc POP_EXCEPT
  op noLoc RERAISE 0
  use cleanup
  reraise noLoc
  use orelse
  stmts e
  use end_

partial def withItems (is_ : List WithItem) (b : List Stmt) (isAsync : Bool) : GM Unit := do
  let i :: rest := is_ | stmts b
  if isAsync then if ← isTop then modify fun s => { s with stes := s.stes.modify s.u.ste ({ · with coro := true }) }
  let block ← label
  let final ← label
  let exit ← label
  let cleanup ← label
  expr i.contextExpr
  let l := loc i.contextExpr.p
  let awaitIt (k : Nat) : GM Unit := do
    op l GET_AWAITABLE k
    const l .none_
    yieldFrom l true
  if isAsync then
    op l BEFORE_ASYNC_WITH
    awaitIt 1
  else op l BEFORE_WITH
  op l SETUP_WITH final
  use block
  push l (if isAsync then .asyncWith else .with_) block final
  match i.optionalVars with
  | some t => expr t .store
  | none => op l POP_TOP
  withItems rest b isAsync
  if isAsync then
    pop
    op l POP_BLOCK
  else
    op noLoc POP_BLOCK
    pop
  exitNones l
  if isAsync then awaitIt 2
  op l POP_TOP
  op l JUMP exit
  use final
  op l SETUP_CLEANUP cleanup
  op l PUSH_EXC_INFO
  op l WITH_EXCEPT_START
  if isAsync then awaitIt 2
  let suppress ← label
  op noLoc POP_JUMP_IF_TRUE suppress
  op noLoc RERAISE 2
  use suppress
  op noLoc POP_TOP
  op noLoc POP_BLOCK
  op noLoc POP_EXCEPT
  op noLoc POP_TOP
  op noLoc POP_TOP
  let exit2 ← label
  op noLoc JUMP exit2
  use cleanup
  reraise noLoc
  use exit2
  use exit

partial def annExpr (e : Expr) : GM Unit := do
  expr e
  op (loc e.p) POP_TOP
partial def annSubscr (e : Expr) : GM Unit := do
  match e with
  | .slice a b c _ => for x in [a, b, c] do x.forM annExpr
  | .tuple es _ => es.forM annSubscr
  | e => annExpr e

partial def match_ (e : Expr) (cs : List MatchCase) : GM Unit := do
  expr e
  let end_ ← label
  let n := cs.length
  let some last := cs.getLast? | return
  let default := isWild last.pattern && n > 1
  let m := if default then n - 1 else n
  let mut i := 0
  for c in cs.take m do
    let l := loc c.pattern.p
    if i + 1 != m then op l COPY 1
    modify ({ · with stores := #[], irrefutable := c.guard.isSome || i + 1 == n, failPop := #[], onTop := 0 })
    pattern c.pattern
    for s in (← get).stores do name l s .store
    if let some g := c.guard then jumpIf l g (← failPop 0) false
    if i + 1 != m then op l POP_TOP
    -- the body may hold other `match` statements
    let saved := (← get).failPop
    stmts c.body
    op noLoc JUMP end_
    modify ({ · with failPop := saved })
    resetFail l
    i := i + 1
  if default then
    let l := loc last.pattern.p
    op l NOP
    if let some g := last.guard then jumpIf l g end_ false
    stmts last.body
  use end_

partial def stmt (s : Stmt) : GM Unit := do
  let l := loc s.p
  match s with
  | .functionDef f => function f false
  | .asyncFunctionDef f => function f true
  | .classDef c => class_ c
  | .typeAlias n tps v p =>
    let nm := match n with | .name n _ => n | _ => ""
    if tps.isEmpty then
      const l (.str nm)
      const l .none_
    else
      op l PUSH_NULL
      enter s!"<generic parameters of {nm}>" .params .params p l.l.toNat
      const l (.str nm)
      typeParams tps
    enter nm .func .alias p l.l.toNat
    discard <| addConst .none_
    expr v
    op l RETURN_VALUE
    closure l (← leave false) 0
    op l BUILD_TUPLE 3
    op l CALL_INTRINSIC_1 11
    if !tps.isEmpty then
      closure l (← leave false) 0
      op l CALL 0
    name l nm .store
  | .return_ v p =>
    let keep := match v with | none | some (.constant ..) => false | _ => true
    let mut at_ := l
    if keep then v.forM expr
    else if let some v := v then
      at_ := loc v.p
      op at_ NOP
    if v.all fun v => v.p.l % Fold.tagBase != p.l % Fold.tagBase then
      at_ := l
      op l NOP
    let at0 := at_
    let (at1, _) ← unwindAll at0 keep false
    match v with
    | none => const at1 .none_
    | some (.constant c _) => const at1 (konst c)
    | _ => pure ()
    op at1 RETURN_VALUE
  | .delete ts _ => exprs ts .del
  | .assign ts v _ =>
    expr v
    let mut n := ts.length
    for t in ts do
      n := n - 1
      if n > 0 then op l COPY 1
      expr t .store
  | .augAssign t o v _ =>
    let tl := loc t.p
    match t with
    | .attribute x n p =>
      expr x
      op tl COPY 1
      nameOp (attrLoc tl n p) LOAD_ATTR n
      expr v
      op l BINARY_OP (binNo o + 13)
      let tl := attrLoc tl n p
      op tl SWAP 2
      nameOp tl STORE_ATTR n
    | .subscript x (.slice a b none q) _ =>
      expr x
      discard <| slice a b none (loc q)
      for _ in [0:3] do op tl COPY 3
      op tl BINARY_SLICE
      expr v
      op l BINARY_OP (binNo o + 13)
      op tl SWAP 4
      op tl SWAP 3
      op tl SWAP 2
      op tl STORE_SLICE
    | .subscript x i _ =>
      expr x
      expr i
      op tl COPY 2
      op tl COPY 2
      op tl BINARY_SUBSCR
      expr v
      op l BINARY_OP (binNo o + 13)
      op tl SWAP 3
      op tl SWAP 2
      op tl STORE_SUBSCR
    | .name n _ =>
      name tl n .load
      expr v
      op l BINARY_OP (binNo o + 13)
      name tl n .store
    | _ => throw "invalid node type for augmented assignment"
  | .annAssign t a v simple _ =>
    if let some v := v then
      expr v
      expr t .store
    let sc := (← getU).scope
    let shown := sc == .module || sc == .cls
    let future := (← get).annotations
    match t with
    | .name n _ =>
      if simple && shown then
        if future then const (loc a.p) (.str (Unparse.expr a)) else expr a
        nameOp l LOAD_NAME "__annotations__"
        const l (.str (← mangle n))
        op l STORE_SUBSCR
    | .attribute x _ _ => if v.isNone then annExpr x
    | .subscript x i _ => if v.isNone then
        annExpr x
        annSubscr i
    | _ => throw "invalid node type for annotated assignment"
    if !simple && !future && shown then annExpr a
  | .for_ t it b e _ =>
    let start ← label
    let body ← label
    let cleanup ← label
    let end_ ← label
    push l .forLoop start end_
    expr it
    let il := loc it.p
    op il GET_ITER
    use start
    op il FOR_ITER cleanup
    op (loc t.p) NOP
    use body
    expr t .store
    stmts b
    op noLoc JUMP start
    use cleanup
    op noLoc END_FOR
    pop
    stmts e
    use end_
  | .asyncFor t it b e _ =>
    if ← isTop then modify fun s => { s with stes := s.stes.modify s.u.ste ({ · with coro := true }) }
    let start ← label
    let except ← label
    let end_ ← label
    expr it
    op (loc it.p) GET_AITER
    use start
    push l .forLoop start end_
    op l SETUP_FINALLY except
    op l GET_ANEXT
    const l .none_
    yieldFrom l true
    op l POP_BLOCK
    expr t .store
    stmts b
    op noLoc JUMP start
    pop
    use except
    op (loc it.p) END_ASYNC_FOR
    stmts e
    use end_
  | .while_ c b e _ =>
    let loop ← label
    let body ← label
    let end_ ← label
    let anchor ← label
    use loop
    push l .whileLoop loop end_
    jumpIf l c anchor false
    use body
    stmts b
    jumpIf l c body true
    pop
    use anchor
    stmts e
    use end_
  | .if_ c a b _ =>
    let end_ ← label
    let next ← if b.isEmpty then pure end_ else label
    jumpIf l c next false
    stmts a
    if !b.isEmpty then
      op noLoc JUMP end_
      use next
      stmts b
    use end_
  | .match_ e cs _ => match_ e cs
  | .raise_ e c _ =>
    match e, c with
    | some e, some c =>
      expr e
      expr c
      op l RAISE_VARARGS 2
    | some e, none =>
      expr e
      op l RAISE_VARARGS 1
    | none, _ => op l RAISE_VARARGS 0
  | .try_ b hs e f _ =>
    let inner := if hs.isEmpty then stmts b else tryExcept l b hs e
    if f.isEmpty then tryExcept l b hs e else tryFinally l f inner
  | .tryStar_ b hs e f _ =>
    let inner := if hs.isEmpty then stmts b else tryStar l b hs e
    if f.isEmpty then tryStar l b hs e else tryFinally l f inner
  | .assert_ e m _ =>
    if (← get).optimize == 0 then
      let end_ ← label
      jumpIf l e end_ true
      op l LOAD_ASSERTION_ERROR
      if let some m := m then
        expr m
        op l CALL 0
      op (loc e.p) RAISE_VARARGS 1
      use end_
  | .import_ as_ _ =>
    for a in as_ do
      const l (.int 0)
      const l .none_
      nameOp l IMPORT_NAME a.name
      let parts := a.name.splitOn "."
      match a.asName with
      | none => name l parts.head! .store
      | some n =>
        let rest := parts.tail
        if rest.isEmpty then name l n .store
        else
          let mut k := rest.length
          for q in rest do
            op l IMPORT_FROM (← addName q)
            k := k - 1
            if k > 0 then
              op l SWAP 2
              op l POP_TOP
          name l n .store
          op l POP_TOP
  | .importFrom m as_ level _ =>
    const l (.int level)
    const l (.tuple (as_.map fun a => .str a.name))
    nameOp l IMPORT_NAME (m.getD "")
    if (as_.head?.map (·.name)) == some "*" then
      op l CALL_INTRINSIC_1 2
      op noLoc POP_TOP
    else
      for a in as_ do
        nameOp l IMPORT_FROM a.name
        name l (a.asName.getD a.name) .store
      op l POP_TOP
  | .global_ .. | .nonlocal_ .. => pure ()
  | .pass_ _ => op l NOP
  | .break_ _ =>
    op l NOP
    let (q, f) ← unwindAll l false true
    let some f := f | throw "'break' outside loop"
    let q ← unwind q f false
    op q JUMP f.exit
  | .continue_ _ =>
    op l NOP
    let (q, f) ← unwindAll l false true
    let some f := f | throw "'continue' not properly in loop"
    op q JUMP f.block
  | .expr e _ =>
    let st ← get
    if st.interactive && st.up.isEmpty then
      expr e
      op l CALL_INTRINSIC_1 1
      op noLoc POP_TOP
    else if e matches .constant .. then op l NOP
    else
      expr e
      op noLoc POP_TOP
  | .with_ is_ b _ => withItems is_ b false
  | .asyncWith is_ b _ => withItems is_ b true
end

/-- How the source is compiled. -/
structure Mode where
  optimize : Nat := 0
  interactive : Bool := false
  topAwait : Bool := false
  annotations : Bool := false
  barry : Bool := false

def run (b : List Stmt ⊕ Expr) (m : Mode) (last : GM Unit) : EIO String St := do
  let fut := match b with
    | .inl ss => match Symtab.future ss with | .ok f => f.annotations | .error _ => false
    | .inr _ => false
  let annotations := m.annotations || fut
  let env : Fold.Env := { optimize := m.optimize, annotations, uid := ← mkCell 1 }
  let b ← match b with
    | .inl ss => do let ss ← (if m.interactive then ss.mapM Fold.stmt else Fold.body ss).run env; pure (.inl ss : List Stmt ⊕ Expr)
    | .inr e => do let e ← (Fold.expr e).run env; pure (.inr e)
  let table ← match ← (Symtab.build (match b with | .inl ss => ss | .inr e => [.expr e e.p]) annotations (← stackRoom 256)).toBaseIO with
    | .ok t => pure t
    | .error e => throw e.msg
  let stes ← table.all.get
  let mut find := {}
  for h : i in [0:stes.size] do find := find.insert (kindNo stes[i].kind, stes[i].p.l) i
  let go : GM Unit := do
    enter "<module>" .module .module {} 1
    let l : Loc := { l := 1, el := 1, c := 0, ec := 0 }
    match b with
    | .inl ss =>
      if m.interactive then
        if Compile.findAnn ss then op l SETUP_ANNOTATIONS
        stmts ss
      else body l ss
    | .inr e => expr e
    last
  let st : St := { stes, find, out := Array.replicate stes.size none, optimize := m.optimize, interactive := m.interactive, topAwait := m.topAwait, annotations }
  match go.run st with
  | .ok _ s => return s
  | .error e _ => throw e

/-- Equal tables of locations or of handlers are one object in a module (`merge_const_one`). -/
def merged (cs : Array (Option Code)) : Array (Option Code) := Id.run do
  let mut seen : Std.HashMap ByteArray ByteArray := {}
  let mut out := Array.mkEmpty cs.size
  for c in cs do
    let some c := c | out := out.push none
    let (lines, excs) := (seen.getD c.lines c.lines, seen.getD c.excs c.excs)
    seen := (seen.insert lines lines).insert excs excs
    out := out.push (some { c with lines, excs })
  return out
/-- The code objects of a module or an expression, by the number of their scope. -/
def program (b : List Stmt ⊕ Expr) (m : Mode) : EIO String (Array (Option Code)) :=
  (merged ·.out) <$> run b m (discard <| leave (b matches .inl _))

/-- The module before its instructions are optimized. -/
def topUnit (b : List Stmt ⊕ Expr) (m : Mode) : EIO String Unit' :=
  (·.u) <$> run b m do
    if b matches .inl _ then const noLoc .none_
    op noLoc RETURN_VALUE

end LeanPython.VM.Bytecode.Gen
