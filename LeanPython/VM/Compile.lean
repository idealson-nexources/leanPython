/- Syntax tree → IR: name resolution from the symbol tables, and rewriting of `yield`/`await`
into statements, so that a suspended frame is described by a stack of blocks (see `K`). -/
import LeanPython.VM.Ops
import LeanPython.VM.Watched
import LeanPython.VM.Symtab
import LeanPython.VM.Unparse
import Std.Data.HashMap
import Std.Data.HashSet
set_option autoImplicit false

namespace LeanPython.VM.Compile
open Syn
open Syn.Symtab (Ste Table Kind has scopeBits sLocal sGlobalExp sGlobalImp sFree sCell dFreeClass dParam)
open Std (HashMap HashSet)

/-- Constructs around the statement being compiled. -/
inductive FB where | loop | other | star
  deriving BEq

/-- Inlined comprehension: its symbols, and the slots of the names it binds. -/
structure Overlay where
  ste : Nat
  slots : HashMap String Nat

/-- A code object under construction. -/
structure CUnit where
  ste : Nat
  kind : Kind
  isAsync : Bool := false
  isLambda : Bool := false
  /-- CPython may meet the variables in another order than the symbol table. -/
  mixed : Bool := false
  name : String
  qual : String
  priv : Option String
  /-- Slots of the function's variables, or of the outer variables a class body reads. -/
  slots : HashMap String Nat := {}
  slotNames : Array String := #[]
  cells : Array Nat := #[]
  caps : Array (Nat × Nat) := #[]
  comps : List Overlay := []
  fb : List FB := []
  names : Array String := #[]
  nameSet : HashSet String := {}
  consts : Array Value := #[]
  first : Option Nat := none
instance : Inhabited CUnit := ⟨{ ste := 0, kind := .module, name := "", qual := "", priv := none }⟩

structure St where
  units : List CUnit := []
  out : Array S := #[]
  poss : Array Nat := #[]
  susp : Bool := false
  pos : Nat := 0
  /-- Line of the expression compiled last. -/
  ln : Nat := 0
  tmp : Nat := 0
  warnings : Array (String × Sp) := #[]
  codes : Array Code := #[]
  codeNo : Nat := 0
  /-- `_co_code_adaptive` or an argument `adaptive=` was met. -/
  adaptive : Bool := false
  /-- The functions compiled so far that begin to trace. -/
  tracers : List String := []
  /-- The constants of the module, by `shapeHash`: equal ones are one object. -/
  tuples : Std.HashMap UInt64 (List Value) := {}

structure Env where
  table : Table
  file : String
  future : Symtab.Future
  st : Cell St
  /-- 0 keeps `assert`, 2 drops docstrings. -/
  optimize : Nat := 0
  interactive : Bool := false
  /-- `await` allowed at module level. -/
  topAwait : Bool := false
  origin : Option Origin := none
  /-- Keep the code objects in `St.codes`. -/
  collect : Bool := false
  /-- See `Options.given`; by `shapeHash`, the first ones first. -/
  given : Std.HashMap UInt64 (List (Constant × Value)) := {}

abbrev CM := ReaderT Env (EIO Err)

def err {α : Type} (m : String) (p : Sp) : CM α := throw { msg := m, p }
def warn (m : String) (p : Sp) : CM Unit := do (← read).st.modify fun s => { s with warnings := s.warnings.push (m, p) }

@[inline] def pk (p : Sp) : Nat := packPos p.l p.el p.c p.ec

def getSt : CM St := do (← read).st.get
def modSt (f : St → St) : CM Unit := do (← read).st.modify f
def unit : CM CUnit := return (← getSt).units.head!
def modUnit (f : CUnit → CUnit) : CM Unit := modSt fun s => { s with units := match s.units with | u :: r => f u :: r | [] => [] }
def steOf (i : Nat) : CM Ste := return (← (← read).table.all.get)[i]!

/-- Next unused child scope matching a syntax node. -/
def kid (kind : Kind) (comp : Nat) (p : Sp) : CM Nat := do
  let u ← unit
  let cur := match u.comps with | o :: _ => o.ste | [] => u.ste
  let t := (← read).table
  let all ← t.all.get
  let s := all[cur]!
  let n := s.kids.size
  let used := if s.used.size == n then s.used else Array.replicate n false
  for i in [s.cursor:n] do
    if used[i]! then continue
    let k := all[s.kids[i]!]!
    if k.kind == kind && k.comp == comp && k.p == p then
      let _ := all
      t.all.modify (·.modify cur fun s =>
        let used := used.set! i true
        let c := if i == s.cursor then i + 1 else s.cursor
        { s with used, cursor := c })
      return s.kids[i]!
  err "compiler: scope not found" p

def mangle (n : String) : CM String := do
  if !n.startsWith "__" then return n
  let u ← unit
  return Symtab.mangleIn u.priv (← steOf u.ste) n

/-- Remember a name for `co_names`. -/
def useName (n : String) : CM Unit := modUnit fun u =>
  if u.nameSet.contains n then u else { u with names := u.names.push n, nameSet := u.nameSet.insert n }
/-- Hash of a constant that tells types and the bits of floats apart. -/
partial def shapeHash : Value → UInt64
  | .str s | .wide s => mixHash 1 (hashStr s)
  | .int n => mixHash 2 (hashInt n)
  | .bytes b => mixHash 3 (hashBytes b)
  | .float f => mixHash 4 f.toBits
  | .complex a b => mixHash 5 (mixHash a.toBits b.toBits)
  | .bool b => if b then 6 else 7
  | .none => 8
  | .ellipsis => 9
  | .tuple xs => xs.foldl (fun h x => mixHash h (shapeHash x)) (10 + xs.usize.toUInt64)
  | _ => 11
/-- Same type and same value; false for what is not a plain constant. -/
partial def sameShape : Value → Value → Bool
  | .str a, .str b | .wide a, .wide b => a == b
  | .int a, .int b => a == b
  | .bytes a, .bytes b => a == b
  | .float a, .float b => !a.isNaN && a.toBits == b.toBits
  | .complex a b, .complex c d => !a.isNaN && !b.isNaN && a.toBits == c.toBits && b.toBits == d.toBits
  | .bool a, .bool b => a == b
  | .none, .none | .ellipsis, .ellipsis => true
  | .tuple a, .tuple b => a.size == b.size && (Array.range a.size).all fun i => sameShape a[i]! b[i]!
  | _, _ => false
/-- The constant of the module that equals this one, as `merge_const_one` gives it, the same for the items of a tuple. -/
partial def shared (v : Value) : CM Value := do
  let v ← match v with
    | .tuple xs => if xs.isEmpty then return v else pure (Value.tuple (← xs.mapM shared))
    | .bytes b => if b.size ≤ 1 then return v else pure v
    | .str s | .wide s => if nameChars s then return mkText (interned s) else pure v
    | .int n => if oneInt n then return v else pure v
    | .float _ | .complex .. => pure v
    | _ => return v
  let h := shapeHash v
  let l := (← getSt).tuples.getD h []
  if let some w := l.find? (sameShape v) then return w
  modSt fun s => { s with tuples := s.tuples.insert h (v :: l) }
  return v
def constE (v : Value) (own := false) : CM E := do
  let v ← if own then pure v else shared v
  modUnit fun u => if u.consts.size < 64 && u.consts.any (fun w => keyEqFast v w == some true) then u else { u with consts := u.consts.push v }
  return .const v

def newSlot (name : String) : CM Nat := do
  let n := (← unit).slotNames.size
  modUnit fun u => { u with slotNames := u.slotNames.push name }
  return n

-- ============================================================
-- Names
-- ============================================================

inductive Ref where
  | slot (i : Nat)
  | glob
  /-- Through the namespace, then the captured slot. -/
  | name (s : Option Nat)

/-- Where a mangled name lives. -/
def resolve (m : String) : CM Ref := do
  let u ← unit
  let outer (cs : List Overlay) : Option Nat := (cs.findSome? (·.slots[m]?)).orElse fun _ => u.slots[m]?
  match u.comps with
  | c :: rest =>
    let s ← steOf c.ste
    match scopeBits (s.syms[m]?.getD 0) with
    | 1 | 5 => match c.slots[m]? with | some i => return .slot i | none => return .glob
    | 4 => match outer rest with | some i => return .slot i | none => return .glob
    | 3 => return if s.seesClass then .name none else .glob
    | _ => return .glob
  | [] =>
    let s ← steOf u.ste
    match scopeBits (s.syms[m]?.getD 0) with
    | 2 => return .glob
    | 1 | 5 =>
      if u.kind.isFn then return match u.slots[m]? with | some i => .slot i | none => .glob
      return .name none
    | 4 =>
      if u.kind == .cls || s.seesClass then return .name ((u.slots["." ++ m]?).orElse fun _ => u.slots[m]?)
      return match u.slots[m]? with | some i => .slot i | none => .glob
    | _ => return if !u.kind.isFn || s.seesClass then .name none else .glob

def forbidden (n : String) (p : Sp) (del : Bool := false) : CM Unit := do
  if n == "__debug__" then err (if del then "cannot delete __debug__" else "cannot assign to __debug__") p

/-- Temporaries: after `slotMark`, `n` is read once, `!n` any number of times. -/
def isTmp (n : String) : Bool := n.startsWith slotMark
def tmpSlot (n : String) : CM Nat := return (← unit).slots[n]?.getD 0

def loadName (n : String) (p : Sp) : CM E := do
  if isTmp n then
    let i ← tmpSlot n
    return if n.startsWith (slotMark ++ "!") then .loc i n 0 else .take i
  if n == "__debug__" then return ← constE (.bool ((← read).optimize == 0))
  let m ← mangle n
  match ← resolve m with
  | .slot i => return .loc i m (pk p)
  | .glob => useName m; return .glob (.of m) (pk p)
  | .name s => useName m; return .name m s (pk p)

def storeName (n : String) (p : Sp) (del : Bool := false) : CM T := do
  if isTmp n then return .loc (← tmpSlot n)
  forbidden n p del
  let m ← mangle n
  match ← resolve m with
  | .slot i => return .loc i
  | .glob => useName m; return .glob (.of m)
  | .name s =>
    if (← unit).kind == .cls then if let some i := s then
      if has ((← steOf (← unit).ste).syms[m]?.getD 0) Symtab.dNonlocal then return .loc i
    useName m; return .name m

-- ============================================================
-- Emission
-- ============================================================

def emit (s : S) (susp : Bool := false) : CM Unit :=
  modSt fun st => { st with out := st.out.push s, poss := st.poss.push st.pos, susp := st.susp || susp }
def at_ (p : Sp) : CM Unit := modSt fun s => { s with pos := pk p, ln := p.l }
def curPosn : CM Nat := return (← getSt).pos

/-- After an operand on another line, the operation at `p` begins a line again. -/
def backTo (p : Sp) (x : E) : E := match x with
  | .line q 0 e => .line q (pk p) e
  | .star q e => .star q (.line 0 (pk p) e)
  | x => .line 0 (pk p) x

/-- What is evaluated first in `e`: a statement begins at that line. -/
partial def firstP (e : Expr) : Sp :=
  let one (l : List Expr) : Sp := match l with | [] => e.p | x :: _ => if l.all isConst then e.p else firstP x
  match e with
  | .binOp a _ b _ => one [a, b]
  | .unaryOp _ a _ => one [a]
  | .boolOp _ es _ => match es with | x :: _ => firstP x | [] => e.p
  | .compare a _ _ | .attribute a _ _ | .subscript a _ _ | .starred a _ | .await_ a _ | .yieldFrom a _ | .namedExpr _ a _ => firstP a
  | .call f _ _ _ => firstP f
  | .ifExp c _ _ _ => firstP c
  | .tuple es _ | .list_ es _ | .set_ es _ => one es
  | .dict ps _ => if ps.all fun (k, _) => k.any isConst then (match ps with | (_, v) :: _ => firstP v | [] => e.p) else match ps with | (some k, _) :: _ => firstP k | (none, v) :: _ => firstP v | [] => e.p
  | .listComp _ (g :: _) _ | .setComp _ (g :: _) _ | .dictComp _ _ (g :: _) _ => firstP g.iter
  | .yield_ (some v) _ => firstP v
  | _ => e.p
where isConst : Expr → Bool
  | .constant .. => true
  | .tuple es _ => es.all isConst
  | .unaryOp _ a _ => isConst a
  | _ => false

/-- Begin a statement at `p` whose first expression is `e`. -/
def atE (e : Expr) (p : Sp) : CM Unit := do
  let q := firstP e
  at_ (if q.l == p.l || q.l == 0 then p else q)
/-- `x` is the last operand of what is at `p`: the line of `p` comes next. -/
def back (p : Sp) (x : E) : CM E := do
  if p.l == 0 || (← getSt).ln == p.l then return x
  modSt ({ · with ln := p.l })
  return backTo p x
def backLast (p : Sp) (es : Array E) : CM (Array E) := do
  match es.back? with
  | some x => return es.set! (es.size - 1) (← back p x)
  | none => return es
/-- A constant operand on a line of its own. -/
def cst (e : Expr) (x : E) : CM E := do
  let l := e.p.l
  if x matches .const _ then
    if l != 0 && l != (← getSt).ln then
      modSt ({ · with ln := l })
      return .line (pk e.p) 0 x
  return x
/-- The line now depends on the way taken. -/
def anyLine : CM Unit := do if (← getSt).ln != 0 then modSt ({ · with ln := 0 })

/-- Collect the statements emitted by `x` into a block. -/
def block (x : CM Unit) : CM Block := do
  let (o, ps, su, pos) ← (← read).st.modifyGet fun s => ((s.out, s.poss, s.susp, s.pos), { s with out := #[], poss := #[], susp := false })
  x
  (← read).st.modifyGet fun s => (.mk s.out s.poss s.susp, { s with out := o, poss := ps, susp := su, pos })

def nm (n : String) (p : Sp := {}) : Expr := .name n p

def fresh (many : Bool := false) : CM String := do
  let n ← (← read).st.modifyGet fun s => (s.tmp, { s with tmp := s.tmp + 1 })
  let name := slotMark ++ (if many then "!" else "") ++ toString n
  let i ← newSlot name
  modUnit fun u => { u with slots := u.slots.insert name i }
  return name
def tmpT (n : String) : CM T := return .loc (← tmpSlot n)

def susp (e : Expr) : Bool := hasYield true e

def within (k : FB) (x : CM Unit) (p : Sp) : CM Unit := do
  if (← unit).fb.length ≥ 20 then err "too many statically nested blocks" p
  modUnit fun u => { u with fb := k :: u.fb }
  x
  modUnit fun u => { u with fb := u.fb.tail }

partial def constV : Constant → Value
  | .none_ => .none
  | .true_ => .bool true
  | .false_ => .bool false
  | .ellipsis => .ellipsis
  | .int n => .int n
  | .float_ f => .float f
  | .imaginary f => .complex 0 f
  | .complex a b => .complex a b
  | .tuple cs => .tuple (cs.map constV).toArray
  | .frozenset _ => .none
  | .string s _ => mkText s
  | .bytes b => .bytes b

/-- Size of a constant, to keep folded ones small as CPython does. -/
partial def constSize : Value → Nat
  | .tuple xs => xs.foldl (fun n x => n + constSize x) xs.size
  | .str s | .wide s => s.length / 16 | .bytes b => b.size / 16
  | _ => 1

/-- Value of an expression made of constants, worked out at compile time where CPython does so. -/
partial def fold (e : Expr) (fuel : Nat := 100) : BaseIO (Option Value) := do
  let run (x : M Value) : BaseIO (Option Value) := do
    match ← x.toBaseIO with
    | .ok v => return if constSize v ≤ 256 then some v else none
    | .error _ => return none
  if fuel == 0 then return none
  match e with
  | .constant (.frozenset _) _ => return none
  | .constant c _ => return some (constV c)
  | .tuple es _ =>
    let mut out := #[]
    for x in es do
      let some v ← fold x (fuel - 1) | return none
      out := out.push v
    return some (.tuple out)
  | .unaryOp op a _ => do
    let some v ← fold a (fuel - 1) | return none
    if v matches .tuple _ | .ellipsis && !(op matches .not_) then return none
    run (if op matches .not_ then return .bool (!(← truthy v)) else unop op v)
  | .binOp a op b _ => do
    let some y ← fold b (fuel - 1) | return none
    let some x ← fold a (fuel - 1) | return none
    let bits (n : Int) : Nat := if n == 0 then 0 else n.natAbs.log2 + 1
    let len : Value → Option Nat
      | .str s | .wide s => some (lenP s) | .bytes b => some b.size | .tuple t => some t.size | _ => none
    let ok := match op, x, y with
      | .mod, .str _, _ | .mod, .wide _, _ | .mod, .bytes _, _ => false
      | .mult, .int m, .int n => bits m + bits n ≤ 128
      | .mult, .int n, o | .mult, o, .int n => match len o with
        | some l => l == 0 || (n ≥ 0 && l * n.toNat ≤ (if o matches .tuple _ then 256 else 4096))
        | none => true
      | .pow, .int m, .int n => n ≤ 0 || bits m * n.toNat ≤ 128
      | .lShift, .int m, .int n => m == 0 || (n ≥ 0 && n ≤ 128 && bits m + n.toNat ≤ 128)
      | _, _, _ => true
    if !ok then return none
    run (binop op x y)
  | .subscript o i _ => do
    let some y ← fold i (fuel - 1) | return none
    let some x ← fold o (fuel - 1) | return none
    if !(x matches .str _ | .wide _ | .bytes _ | .tuple _) then return none
    run (getitem x y)
  | _ => return none

/-- Type name of an expression whose type is evident. -/
def typeText : Expr → Option String
  | .tuple .. => some "tuple" | .list_ .. | .listComp .. => some "list" | .dict .. | .dictComp .. => some "dict"
  | .set_ .. | .setComp .. => some "set" | .generatorExp .. => some "generator" | .lambda_ .. => some "function"
  | .fstring .. | .formattedValue .. => some "str"
  -- (a constant since `ast_opt.c`)
  | .name "__debug__" .. => some "bool"
  | .constant c _ => some (match c with
    | .none_ => "NoneType" | .true_ | .false_ => "bool" | .ellipsis => "ellipsis" | .int _ => "int" | .float_ _ => "float"
    | .imaginary _ | .complex .. => "complex" | .tuple _ => "tuple" | .frozenset _ => "frozenset" | .string .. => "str" | .bytes _ => "bytes")
  | _ => none

def checkCaller (f : Expr) : CM Unit := do
  match f with
  | .lambda_ .. => pure ()
  | f => if let some t := typeText f then warn s!"'{t}' object is not callable; perhaps you missed a comma?" f.p
def checkSub (o i : Expr) : CM Unit := do
  let bad := match o with
    | .constant c _ => match c with | .none_ | .ellipsis | .int _ | .float_ _ | .imaginary _ | .true_ | .false_ => true | _ => false
    | .set_ .. | .setComp .. | .generatorExp .. | .lambda_ .. | .name "__debug__" .. => true
    | _ => false
  if bad then warn s!"'{(typeText o).getD ""}' object is not subscriptable; perhaps you missed a comma?" o.p
  let seq := match o with
    | .constant (.string ..) _ | .constant (.bytes _) _ | .tuple .. | .list_ .. | .listComp .. | .fstring .. | .formattedValue .. => true
    | _ => false
  if seq then
    if let some t := typeText i then
      if t != "int" && t != "bool" then
        warn s!"{(typeText o).getD ""} indices must be integers or slices, not {t}; perhaps you missed a comma?" o.p
def checkCompare (a : Expr) (r : List (CmpOp × Expr)) (p : Sp) : CM Unit := do
  if r.all fun (op, _) => !(op matches .is_ | .isNot) then return
  let lit (e : Expr) : BaseIO (Option String) := do
    match ← fold e with
    | none | some .none | some (.bool _) | some .ellipsis => return none
    | some v => typeName v
  let mut l := a
  for (op, b) in r do
    let (is, neg) := match op with | .is_ => (true, false) | .isNot => (true, true) | _ => (false, false)
    let t ← if is then (do match ← lit l with | some t => pure (some t) | none => lit b) else pure none
    if let some t := t then
      warn (if neg then s!"\"is not\" with '{t}' literal. Did you mean \"!=\"?" else s!"\"is\" with '{t}' literal. Did you mean \"==\"?") p
      return
    l := b

/-- A sum in a pattern must be a complex literal. -/
def checkComplex : Expr → CM Unit
  | .binOp a _ b _ => do
    let isReal : Expr → Bool | .constant (.imaginary _) _ | .constant (.complex ..) _ => false | .constant .. => true | _ => false
    let r := match a with | .unaryOp _ x _ => x | x => x
    if !isReal r then err "real number required in complex literal" r.p
    if !(b matches .constant (.imaginary _) _ | .constant (.complex ..) _) then err "imaginary number required in complex literal" b.p
  | _ => pure ()

/-- `update_start_location_to_match_attr`: what is done with the attribute `n`, whose range is `f`, is reported on its line. -/
def attrPos (f p : Sp) (n : String) : Sp :=
  if p.l == f.el then p else
  let w := n.length
  if w ≤ f.ec then { p with l := f.el, c := f.ec - w } else { p with l := f.el }

/-- Is this a name met where tracing begins? -/
def beginsTrace (n : String) : Bool :=
  n == "settrace" || n == "set_trace" || n == "f_trace_opcodes" || n == "set_events" || n == "set_local_events" || n == "breakpoint"
/-- Among the names of a function that calls one of the same file which begins to trace: it waits meanwhile, and the other may set its `f_trace`. -/
def callsTracer : String := "tracer="
/-- What begins to trace, or waits for it; the library itself does without. -/
def isTracer (i : CodeInfo) : Bool :=
  i.names.any (fun n => beginsTrace n || n == callsTracer)
    && !i.file.startsWith "<frozen" && (i.file.splitOn "/lib/python3.12/").length == 1

/-- Code whose bytecode is run, for the specialized instructions that it shows: 0 none, 1 what is typed at the prompt,
2 all but the library (copies that the program made of its code count as the program's), 3 all (`-X adaptive`). -/
initialize observing : Cell Nat ← mkCell 0
/-- Among the names of code that asks for specialized instructions, or that holds such code. -/
def asksAdaptive : String := "adaptive="
/-- Directories that `LEANPYTHON_LIB` names, each with a `/` at the end. -/
initialize libDirs : Cell (List String) ← mkCell []
/-- CPython's tests, beside the library in one of these directories, are programs. -/
def ofLibrary (file : String) : BaseIO Bool := do
  if file.startsWith "<frozen" || (file.splitOn "/lib/python3.12/").length > 1 || (file.splitOn "/PythonLib/cpython/").length > 1 then return true
  return (← libDirs.get).any fun d => file.startsWith d && !file.startsWith (d ++ "test/")
/-- Does this code show the forms that its instructions take? -/
@[noinline] def observes (i : CodeInfo) : BaseIO Bool := do
  match ← observing.get with
  | 0 => return false
  | 1 => return i.file == "<stdin>"
  | 2 => if i.remade then return true else return !(← ofLibrary i.file)
  | _ => return true
def mkCodeT (info : CodeInfo) (body : Thunk Block) : BaseIO Code := do
  if info.names.back? == some asksAdaptive then if !(← ofLibrary info.file) then observing.modify (max 2)
  let info := { info with simple := info.nkw == 0 && !info.hasVar && !info.hasKw && info.cells.isEmpty && info.caps.isEmpty && !info.coded, tracer := isTracer info }
  let r ← mkU (Code.mk info body .none)
  let c ← mkObj codeT (.opq r)
  tellCode c
  return .mk info body c
def mkCode (info : CodeInfo) (body : Block) : BaseIO Code := mkCodeT info (.pure body)

/-- Run `x` in a new code object; returns it and its description. -/
def withUnit (ste : Nat) (name qual : String) (params : Array String) (isAsync isLambda : Bool) (x : CM Unit) (npos : Nat := params.size) : CM (Block × CUnit) := do
  let s ← steOf ste
  let parent := (← getSt).units.head?
  let mut slots : HashMap String Nat := {}
  let mut slotNames := #[]
  let mut cells := #[]
  let mut caps := #[]
  let cellNames := s.order.filter fun n => scopeBits s.syms[n]! == sCell
  if s.kind.isFn then
    let locals := s.order.filter fun n => scopeBits s.syms[n]! == sLocal
    for n in params ++ locals ++ cellNames.qsort (· < ·) do
      if !slots.contains n then
        slots := slots.insert n slotNames.size
        slotNames := slotNames.push n
    for n in cellNames.qsort (· < ·) do cells := cells.push slots[n]!
  else for (n, on) in [("__class__", s.needsClass), ("__classdict__", s.needsClassdict)] do
    if on then
      cells := cells.push slotNames.size
      slots := slots.insert n slotNames.size
      slotNames := slotNames.push n
  let free := s.order.filter fun n => n != "__classdict__" && let f := s.syms[n]!; scopeBits f == sFree || ((s.kind == .cls || s.seesClass) && has f dFreeClass)
  let mut first := none
  for n in free.qsort (· < ·) do
    let src := parent.bind fun u => (u.comps.findSome? (·.slots[n]?)).orElse fun _ => u.slots[n]?
    match src with
    | some i =>
      let j := slotNames.size
      caps := caps.push (i, j)
      -- a class body keeps its own `__class__` apart from the enclosing one
      slots := slots.insert (if slots.contains n then "." ++ n else n) j
      slotNames := slotNames.push n
    | none => if scopeBits s.syms[n]! == sFree then err s!"compiler: no slot for '{n}'" s.p
  -- `super()` takes the first of the arguments given by position, not `*args`
  if npos > 0 then first := some 0
  let u : CUnit := { ste, kind := s.kind, isAsync, isLambda, name, qual, priv := parent.bind (·.priv), slots, slotNames, cells, caps, first }
  let saved ← (← read).st.modifyGet fun st => ((st.pos, st.tmp), { st with units := u :: st.units, tmp := 0 })
  let b ← block x
  (← read).st.modifyGet fun st => ((b, st.units.head!), { st with units := st.units.tail!, pos := saved.1, tmp := saved.2 })

/-- May control reach the end of the block? -/
partial def fallsThrough : Block → Bool
  | .mk ss _ _ => match ss.back? with
    | some (.ret _) | some (.raise ..) => false
    | some (.ite _ a b) => fallsThrough a || fallsThrough b
    | _ => true

/-- Code object of a finished unit. -/
def finish (u : CUnit) (b : Block) (p : Sp) (i : CodeInfo) : CM Code := do
  let u := if fallsThrough b && !u.consts.any (· matches .none) then { u with consts := u.consts.push .none } else u
  let s ← steOf u.ste
  let flags := (if u.kind.isFn then 3 else 0) + (if i.hasVar then 4 else 0) + (if i.hasKw then 8 else 0)
    + (if s.nested && u.kind.isFn then 16 else 0) + (match i.kind with | .plain => 0 | .gen => 32 | .coro => 128 | .agen => 512)
    + (if (← read).future.annotations then 0x1000000 else 0) + (if (← read).future.barry then 0x400000 else 0) + (← read).future.old
  let seesNs := s.seesClass
  let inlines ← if u.mixed || u.kind == .params || s.needsClassdict || s.seesClass then pure true else s.kids.anyM fun k => return (← steOf k).inlined
  let no ← (← read).st.modifyGet fun s => (s.codeNo, { s with codeNo := s.codeNo + 1, adaptive := s.adaptive || u.nameSet.contains "_co_code_adaptive" })
  let names ← if !u.kind.isFn then pure u.names else
    if u.names.any beginsTrace then
      modSt fun s => { s with tracers := u.name :: s.tracers }
      pure u.names
    else pure (if (← getSt).tracers.any u.nameSet.contains then u.names.push callsTracer else u.names)
  -- the code around it tells too: it is made and run first
  let names := if (← getSt).adaptive then names.push asksAdaptive else names
  let c ← mkCode { i with name := u.name, origin := (← read).origin, no, ste := u.ste, inlines, qual := u.qual, file := (← read).file, line := if i.line == 0 then p.l else i.line, endLine := p.el, slotNames := u.slotNames
                          cells := u.cells, caps := u.caps, names, consts := u.consts, flags, useNs := seesNs, hasClass := u.kind == .cls && s.needsClass } b
  if (← read).collect then (← read).st.modify fun s => { s with codes := s.codes.push c }
  modUnit fun u => { u with consts := u.consts.push c.self }
  return c

/-- Qualified name of a function or class about to be created. -/
def qualOf (name : String) : CM String := do
  let us : List CUnit := (← getSt).units
  let us : List CUnit := match us with
    | u :: r => if u.kind == .params || u.kind == .bound then r else u :: r
    | [] => []
  match us with
  | [] => return name
  | u :: _ =>
    if u.kind == .module then return name
    let s ← steOf u.ste
    if scopeBits (s.syms[Symtab.mangleIn u.priv s name]?.getD 0) == sGlobalExp then return name
    return if u.kind.isFn && u.kind != .params && u.kind != .bound && s.comp == 0 then s!"{u.qual}.<locals>.{name}" else s!"{u.qual}.{name}"

def argList (a : Arguments) : List Arg := a.posOnlyArgs ++ a.args ++ a.kwOnlyArgs ++ a.varArg.toList ++ a.kwArg.toList

def isConstE : E → Bool | .const _ => true | _ => false
def constOf : E → Value | .const v => v | _ => .none
/-- Run `x` without recording the constants it meets. -/
def quiet {α : Type} (x : CM α) : CM α := do
  -- taken out: a second holder would have them copied at the next change
  let cs ← (← read).st.modifyGet fun s => match s with
    | { units := u :: r, .. } => (u.consts, { s with units := { u with consts := #[] } :: r })
    | s => (#[], s)
  let a ← x
  modUnit ({ · with consts := cs })
  return a
/-- Literal displays that are only looked through (membership tests, loops) become constants. -/
def container (e : Expr) (x : CM E) : CM E := do
  let all (es : List Expr) := !es.isEmpty && es.all (firstP.isConst ·)
  let y ← match e with
    | .set_ es _ | .list_ es _ => if all es then quiet x else return ← x
    | _ => return ← x
  match y with
  | .set _ #[.star _ (.const v)] | .set _ #[.star _ (.line _ _ (.const v))] => constE v
  | .set _ es =>
    if !es.all isConstE then return y
    match ← (constSet (es.map constOf)).toBaseIO with
    | .ok s => constE (.fset (← mkU s))
    | .error _ => return y
  | .list es => if es.all isConstE then constE (.tuple (es.map constOf)) else return y
  | _ => return y

mutual

partial def expr (e : Expr) : CM E := do
  let l := e.p.l
  let x ← expr1 e
  if l == 0 || (← getSt).ln == l then return x
  if x matches .const _ | .slice .. | .and_ .. | .or_ .. | .ite .. | .attr .. | .meth .. | .line 0 .. then return x
  modSt ({ · with ln := l })
  return .line (pk e.p) 0 x

/-- Elements of a list or set; from three constants on they are stored together. -/
partial def display (es : List Expr) (whole : Sp) : CM (Array E) := do
  if es.length < 3 || !es.all (firstP.isConst ·) then return ← items es whole
  let xs ← quiet (items es whole)
  if xs.all isConstE then discard <| constE (.tuple (xs.map constOf))
  return xs

/-- The object that the tree of a program has for this constant. -/
partial def givenAs (c : Constant) : CM (Option Value) := do
  let g := (← read).given
  if g.isEmpty then return none
  return ((g.getD (shapeHash (constV c)) []).find? (·.1.same c)).map (·.2)

/-- A constant with frozen sets, built once per evaluation: such constants only come from hand-made trees. -/
partial def deepConst (c : Constant) : CM E := do
  let rec sets : Constant → Bool | .frozenset _ => true | .tuple cs => cs.any sets | _ => false
  if let some v ← givenAs c then return ← constE v true
  match c with
  | .frozenset cs => return .call 0 (← constE fsetT) #[.tuple (← cs.toArray.mapM deepConst)]
  | .tuple cs => if sets c then return .tuple (← cs.toArray.mapM deepConst) else constE (constV c)
  | c => constE (constV c)

partial def expr1 (e : Expr) : CM E := do
  if e matches .binOp .. | .unaryOp .. | .tuple .. | .subscript .. then
    if let some v ← fold e then return ← constE v
  match e with
  | .name n p => loadName n p
  | .constant c _ => match c with
    | .none_ | .true_ | .false_ | .ellipsis => constE (constV c)
    | .string .. | .int _ => constE ((← givenAs c).getD (constV c))
    | c => deepConst c
  | .binOp a op b p => do
    let x ← expr a
    let y ← expr b
    let x ← if x matches .const _ then cst a x else pure x
    return .bin (pk p) op x (← back p (← cst b y))
  | .unaryOp op a p => do
    return .un (pk p) op (← back p (← expr a))
  | .boolOp op es p => do
    let several := (← getSt).ln != 0 && p.l != p.el
    let es ← es.mapM fun e => do let x ← cst e (← expr e); if several then { anyLine }; return x
    let f := (match op with | .and_ => E.and_ | .or_ => E.or_) (pk p)
    match es.reverse with
    | [] => return default
    | l :: r => return r.foldl (fun acc x => f x acc) l
  | .compare a cs p => do
    checkCompare a cs p
    let x ← expr a
    let r ← cs.toArray.mapM fun (o, x) => do
      return (o, ← if o matches .in_ | .notIn then container x (expr x) else expr x)
    let x ← cst a x
    let mut r' := #[]
    for (o, y) in r, (_, e) in cs do r' := r'.push (o, ← cst e y)
    if let some (o, y) := r'.back? then r' := r'.set! (r'.size - 1) (o, ← back p y)
    return .cmp (pk p) x r'
  | .call f args kws p => callE f args kws p
  | .attribute o n p => do
    let m ← mangle n
    useName m
    let q := attrPos p p n
    return .attr (pk q) (← back { q with l := q.l } (← cst o (← expr o))) (.of m)
  | .subscript o i p => do
    checkSub o i
    let x ← cst o (← expr o)
    return .sub (pk p) x (← back p (← cst i (← expr i)))
  | .starred _ p => err "can't use starred expression here" p
  | .ifExp c a b p => do
    let several := (← getSt).ln != 0 && p.l != p.el
    let f (e : Expr) : CM E := do let x ← cst e (← expr e); if several then { anyLine }; return x
    return .ite (← f c) (← f a) (← f b)
  | .lambda_ ps b p => do
    let all := ps.defaults ++ ps.kwDefaults.filterMap id
    all.forM fun _ => pure ()
    checkParams ps
    let ds ← ps.defaults.toArray.mapM expr
    let ks ← ps.kwDefaults.toArray.mapM (·.mapM expr)
    let s ← kid .func 0 p
    funcE s "<lambda>" ps (.inr b) false p p.l ds ks none
  | .listComp x gs p => comp 1 gs x none p
  | .setComp x gs p => comp 2 gs x none p
  | .dictComp k v gs p => comp 3 gs k (some v) p
  | .generatorExp x gs p => genexp x gs p
  | .fstring ps _ => return .fstr (← ps.toArray.mapM expr)
  | .formattedValue e c s p => return .fmt (pk p) (← back p (← expr e)) c (← s.mapM expr)
  | .namedExpr t v _ => do
    modUnit ({ · with mixed := true })
    let v ← expr v
    match t with
    | .name n p => return .walrus (← storeName n p) v
    | t => err "cannot use assignment expressions with this target" t.p
  | .slice a b c _ => do
    let f (x : Option Expr) : CM E := match x with | some x => expr x | none => constE .none
    return .slice (← f a) (← f b) (← f c)
  | .tuple es _ => do
    let xs ← items es e.p
    if xs.all isConstE then return ← constE (.tuple (xs.map constOf))
    return .tuple (← backLast e.p xs)
  | .list_ es p => return .list (← backLast p (← display es p))
  | .set_ es p =>
    let xs ← display es p
    if xs.size > 2 && xs.all isConstE then
      if let .ok s ← (constSet (xs.map constOf)).toBaseIO then
        return .set (pk p) (← backLast p #[.star (pk p) (.const (.fset (← mkU s)))])
    return .set (pk p) (← backLast p xs)
  | .dict ps p => do
    let allConst := ps.all fun (k, _) => k.any (firstP.isConst ·)
    let mut out := #[]
    for (k, v) in ps do
      let k ← k.mapM fun k => do if allConst then quiet (expr k) else cst k (← expr k)
      out := out.push (k, ← cst v (← expr v))
    if allConst && !ps.isEmpty then
      let ks := out.map fun (k, _) => (k.map constOf).getD .none
      if ks.size > 1 then discard <| constE (.tuple ks) else discard <| constE ks[0]!
    if let some (k, v) := out.back? then out := out.set! (out.size - 1) (k, ← back p v)
    return .dict (pk p) out
  | .await_ _ p | .yield_ _ p | .yieldFrom _ p => do
    checkSuspension e
    err "suspension in an unsupported position" p

/-- Elements of the display or call `whole`, where `*x` is allowed: that it cannot be unpacked is an error of the whole. -/
partial def items (es : List Expr) (whole : Sp) : CM (Array E) := do
  let own := !es.all (firstP.isConst ·)
  es.toArray.mapM fun e => do match e with
    | .starred x p => return .star (pk whole) (← back p (← expr x))
    | e => let x ← expr e; if own then cst e x else return x

/-- An argument; also constants on a line of their own are told of. -/
partial def arg (e : Expr) : CM E := do
  cst e (← expr e)

partial def callE (f : Expr) (args : List Expr) (kws : List CallKeyword) (p : Sp) : CM E := do
  checkCaller f
  let mut seen : List String := []
  for k in kws do
    if let some n := k.name then
      forbidden n k.p
      if seen.contains n then err s!"keyword argument repeated: {n}" k.p
      seen := n :: seen
      if n == "adaptive" then modSt ({ · with adaptive := true })
  if let .name "super" q := f then
    if args.isEmpty && kws.isEmpty then
      let u ← unit
      if u.kind.isFn then
        if let .glob .. := ← loadName "super" q then
          let c := match ← resolve "__class__" with | .slot i => some i | _ => none
          return .super0 (pk p) c u.first
  let star := args.any fun a => match a with | .starred .. => true | _ => false
  -- `maybe_optimize_method_call`: the other calls are reported where they begin
  let p ← match f with
    | .attribute o n fp =>
      if p.l == fp.el || star || kws.any (·.name.isNone) || args.length + kws.length + (if kws.isEmpty then 0 else 1) ≥ 30 then pure p else
      let imported ← match o with
        | .name m _ => pure (has ((← steOf 0).syms[m]?.getD 0) Symtab.dImport)
        | _ => pure false
      pure (if imported then p else attrPos fp p n)
    | _ => pure p
  if kws.isEmpty && !star then
    match f with
    | .attribute o n fp =>
      let q := attrPos fp fp n
      if p.l == q.l then
        let o ← back q (← cst o (← expr o))
        let m ← mangle n
        useName m
        return .meth (pk p) (pk q) o (.of m) (← backLast q (← args.toArray.mapM arg))
    | _ => pure ()
    let f ← expr f
    return .call (pk p) f (← backLast p (← args.toArray.mapM arg))
  let f ← expr f
  let as_ ← items args p
  let ks ← kws.toArray.mapM fun k => return (k.name, ← arg k.value)
  if let some (n, x) := ks.back? then return .callX (pk p) f as_ (ks.set! (ks.size - 1) (n, ← back p x))
  return .callX (pk p) f (← backLast p as_) ks

/-- Slots for the names bound by a comprehension running inside the current frame. -/
partial def openComp (s : Nat) (separate : Bool) : CM (Array Nat) := do
  let c ← steOf s
  let u ← unit
  let mut m : HashMap String Nat := {}
  let mut slots := #[]
  for n in c.order do
    let f := c.syms[n]!
    if has f dParam then continue
    let sc := scopeBits f
    if sc == sLocal || sc == sCell then
      let shared := if separate || !u.kind.isFn then none else u.slots[n]?
      let i ← match shared with
        | some i => pure i
        | none => newSlot (slotMark ++ n)
      if shared.isNone && sc == sCell then modUnit fun u => { u with cells := u.cells.push i }
      m := m.insert n i
      slots := slots.push i
  modUnit fun u => { u with comps := { ste := s, slots := m } :: u.comps }
  return slots
partial def closeComp : CM Unit := modUnit fun u => { u with comps := u.comps.tail }

partial def comp (kind : Nat) (gs : List Comprehension) (x : Expr) (v : Option Expr) (p : Sp) : CM E := do
  let g :: rest := gs | err "empty comprehension" p
  let first ← container g.iter (expr g.iter)
  let first ← back p first
  let several := p.l != p.el
  let expr := fun (e : Expr) => do if several then anyLine
                                   expr e
  let s ← kid .func kind p
  let fresh ← openComp s false
  let mut out := #[G.mk (pk g.iter.p) (← target g.target) first (← g.ifs.toArray.mapM expr)]
  for h in rest do
    let it ← container h.iter (expr h.iter)
    out := out.push (G.mk (pk h.iter.p) (← target h.target) it (← h.ifs.toArray.mapM expr))
  let x ← expr x
  let v ← match v with
    | some v => expr v
    | none => pure default
  closeComp
  let c := E.comp (pk p) (kind - 1) fresh out x v
  if !several then return c
  modSt ({ · with ln := p.l })
  return .line 0 (pk p) c

partial def genexp (x : Expr) (gs : List Comprehension) (p : Sp) : CM E := do
  let g :: _ := gs | err "empty comprehension" p
  let it ← container g.iter (expr g.iter)
  let s ← kid .func 4 p
  let st ← steOf s
  let qual ← qualOf "<genexpr>"
  let (b, u) ← withUnit s "<genexpr>" qual #[".0"] st.coro false do
    at_ p
    let rec go (outer : Bool) : List Comprehension → CM Unit
      | [] => do stmt (.expr (.yield_ (some x) x.p) x.p)
      | g :: r => do
        let body := conds g.ifs (go false r)
        if g.isAsync then
          let it ← if outer then pure (E.loc 0 ".0" 0) else return ← asyncFor g.target (← expr (← hoist g.iter)) true body (pure ()) p
          asyncFor g.target it false body (pure ()) p
        else
          let it ← if outer then pure (E.star 0 (.loc 0 ".0" 0)) else container g.iter (hexpr g.iter)
          let (t, post) ← targetS g.target
          let b ← block do post; body
          emit (.for_ (pk g.iter.p) t it b default) b.susp
    go true gs
  let code ← finish u b p { name := "", qual := "", file := "", params := #[".0"], npos := 1, kind := if st.coro then .agen else .gen }
  return .call (pk p) (.fn code #[] #[] none) #[.intr (pk g.iter.p) (if g.isAsync then .aiter else .iter) #[it]]

/-- Nested conditions around `k`. -/
partial def conds (cs : List Expr) (k : CM Unit) : CM Unit := do
  match cs with
  | [] => k
  | c :: r =>
    let c ← hexpr c
    let b ← block (conds r k)
    emit (.ite c b default) b.susp

partial def checkParams (a : Arguments) : CM Unit := for x in argList a do forbidden x.name x.p

/-- Function object from its body; defaults and annotations are already compiled. -/
partial def funcE (ste : Nat) (name : String) (ps : Arguments) (body : List Stmt ⊕ Expr) (isAsync : Bool) (p : Sp) (line : Nat)
    (ds : Array E) (ks : Array (Option E)) (ann : Option E) : CM E := do
  let s ← steOf ste
  let qual ← qualOf name
  let params ← (argList ps).toArray.mapM fun a => mangle a.name
  let optimize := (← read).optimize
  let doc := match body with
    | .inl (.expr (.constant (.string d _) _) _ :: _) => if optimize < 2 then some d else none
    | _ => none
  let (b, u) ← withUnit ste name qual params isAsync (body matches .inr _) (npos := ps.posOnlyArgs.length + ps.args.length) do
    match body with
    | .inl ss =>
      discard <| constE (match doc with | some d => mkText d | none => .none)
      match ss with
      | .expr (.constant (.string ..) _) _ :: rest =>
        -- nothing is executed for the text itself
        if rest.isEmpty then at_ { p with l := line }; emit .pass
        stmts rest
      | _ => stmts ss
    | .inr e =>
      discard <| constE .none
      at_ e.p
      let v ← hexpr e
      emit (.ret v)
  let kind : CodeKind := if isAsync then (if s.gen then .agen else .coro) else if s.gen then .gen else .plain
  let code ← finish u b p { name := "", qual := "", file := "", line, params, nposonly := ps.posOnlyArgs.length
                            npos := ps.posOnlyArgs.length + ps.args.length, nkw := ps.kwOnlyArgs.length
                            hasVar := ps.varArg.isSome, hasKw := ps.kwArg.isSome, kind, doc }
  return .fn code ds ks ann

/-- Annotations of a function, in the current scope. -/
partial def annsE (ps : Arguments) (returns : Option Expr) (pre : List Expr) (p : Sp) : CM (Option E) := do
  let order := ps.posOnlyArgs ++ ps.args ++ ps.varArg.toList ++ ps.kwOnlyArgs ++ ps.kwArg.toList
  let names ← (order.filter (·.annotation.isSome)).mapM fun a => mangle a.name
  let names := names ++ (if returns.isSome then ["return"] else [])
  if names.isEmpty then return none
  let items ← (names.zip pre).toArray.mapM fun (n, x) => return (n, ← annE x p)
  return some (.annDict items)
partial def annsOf (ps : Arguments) (returns : Option Expr) : List Expr :=
  (ps.posOnlyArgs ++ ps.args ++ ps.varArg.toList ++ ps.kwOnlyArgs ++ ps.kwArg.toList).filterMap (·.annotation) ++ returns.toList

/-- `p`: the place of the function, where CPython puts an error in unpacking `*args: *b`. -/
partial def annE (x : Expr) (p : Sp) : CM E := do
  if (← read).future.annotations then return ← constE (mkText (Unparse.expr x))
  match x with
  | .starred y _ => return .star (pk p) (← expr y)
  | x => expr x

-- ------------------------------------------------------------
-- Type parameters
-- ------------------------------------------------------------

partial def typeParamE (t : TypeParam) : CM E := do
  let n := mkText t.name
  let p := pk t.p
  match t.kind with
  | 1 => return .intr p .typeVarTuple #[.const n]
  | 2 => return .intr p .paramSpec #[.const n]
  | _ => match t.bound with
    | none => return .intr p .typeVar #[.const n, .const .none, .const (.bool false)]
    | some b =>
      let s ← kid .bound 0 t.p
      let f ← lazyE s t.name b b.p
      return .intr p .typeVar #[.const n, f, .const (.bool (b matches .tuple ..))]

/-- Function without parameters computing an expression on demand. -/
partial def lazyE (ste : Nat) (name : String) (x : Expr) (first : Sp) : CM E := do
  let (b, u) ← withUnit ste name (← qualOf name) #[] false false do
    at_ x.p
    emit (.ret (← expr x))
  return .fn (← finish u b first { name := "", qual := "", file := "" }) #[] #[] none

/-- Run `body` in the scope of type parameters, given the tuple of parameters; the scope is called at once. -/
partial def withParams (name : String) (tps : List TypeParam) (params : Array String) (args : Array E) (p : Sp) (line : Nat) (priv : Option String) (isCls : Bool)
    (body : E → CM E) : CM E := do
  let s ← kid .params 0 p
  let nm := s!"<generic parameters of {name}>"
  let (b, u) ← withUnit s nm (← qualOf nm) params false false do
    if let some c := priv then modUnit fun u => { u with priv := some c }
    at_ p
    let mut ts := #[]
    for t in tps do
      let v ← typeParamE t
      let x ← storeName t.name t.p
      emit (.assign #[x] v)
      ts := ts.push (← loadName t.name t.p)
    if isCls then
      emit (.assign #[← storeName ".type_params" p] (.tuple ts))
      emit (.ret (← body (← loadName ".type_params" p)))
    else emit (.ret (← body (.tuple ts)))
  let code ← finish u b p { name := "", qual := "", file := "", params, npos := params.size, line }
  return .call (pk p) (.fn code #[] #[] none) args

-- ------------------------------------------------------------
-- Assignment targets
-- ------------------------------------------------------------

partial def target (t : Expr) (del : Bool := false) : CM T := do
  match t with
  | .name n p => storeName n p del
  | .attribute o n p => do
    forbidden n p del
    let m ← mangle n
    useName m
    let q := attrPos p p n
    return .attr (pk q) (← back q (← cst o (← expr o))) (.of m)
  | .subscript o i p => do
    checkSub o i
    let x ← cst o (← expr o)
    return .sub (pk p) x (← back p (← cst i (← expr i)))
  | .tuple es p | .list_ es p => do
    let isStar : Expr → Bool := fun e => match e with | .starred .. => true | _ => false
    let k := es.findIdx? isStar
    if let some i := k then
      if i ≥ 256 then err "too many expressions in star-unpacking assignment" p
    if (es.filter isStar).length > 1 then err "multiple starred expressions in assignment" p
    let ts ← es.toArray.mapM fun e => match e with
      | .starred e _ => target e del
      | e => target e del
    if p.l == p.el then return .seq (pk p) ts k
    return .at_ (pk p) (.seq (pk p) (ts.zipWith (fun t (e : Expr) => .at_ (pk e.p) t) es.toArray) k)
  | .starred _ p => err "starred assignment target must be in a list or tuple" p
  | t => err "cannot assign to expression" t.p

/-- Target that may contain suspensions: a simple one, and what remains to do after storing. -/
partial def targetS (t : Expr) : CM (T × CM Unit) := do
  if !susp t then return (← target t, pure ())
  let x ← fresh
  return (← tmpT x, do
    let t' ← hoistTarget t
    emit (.assign #[← target t'] (← expr (nm x))))

partial def hoistTarget (t : Expr) : CM Expr := do
  match t with
  | .attribute o n p => return .attribute (← hoist o) n p
  | .subscript o i p => match ← hoistSeq [o, i] with
    | [o, i] => return .subscript o i p
    | _ => return t
  | .tuple es p => return .tuple (← es.mapM hoistTarget) p
  | .list_ es p => return .list_ (← es.mapM hoistTarget) p
  | .starred x p => return .starred (← hoistTarget x) p
  | t => return t

-- ------------------------------------------------------------
-- Suspension points
-- ------------------------------------------------------------

partial def checkSuspension (e : Expr) : CM Unit := do
  let u ← unit
  let top := (← read).topAwait && u.kind == .module
  match e with
  | .yield_ _ p => if !u.kind.isFn then err "'yield' outside function" p
  | .yieldFrom _ p =>
    if !u.kind.isFn then err "'yield from' outside function" p
    if u.isAsync then err "'yield from' inside async function" p
  | .await_ _ p =>
    if !top then
      if !u.kind.isFn then err "'await' outside function" p
      if !u.isAsync then
        if (← steOf u.ste).comp == 0 then err "'await' outside async function" p
  | _ => pure ()

partial def saveTmp (e : Expr) : CM Expr := do
  match e with
  | .constant .. => return e
  | .name n _ => if isTmp n then return e
  | _ => pure ()
  let t ← fresh
  emit (.assign #[← tmpT t] (← expr e))
  return nm t e.p

/-- Hoist a sequence evaluated left to right. -/
partial def hoistSeq (es : List Expr) : CM (List Expr) := do
  match es with
  | [] => return []
  | e :: rest =>
    if !(e :: rest).any susp then return e :: rest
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
  let bad {α : Type} : CM α := err "unexpected suspension" e.p
  let resume (p : Sp) (f : T → S) (drop : Bool := false) : CM Expr := do
    if drop then emit (f .drop) true; return e
    let t ← fresh
    let saved ← curPosn
    at_ p
    emit (f (← tmpT t)) true
    modSt fun s => { s with pos := saved }
    return nm t p
  match e with
  | .yield_ v p => do
    checkSuspension e
    let v ← hexpr (v.getD (.constant .none_ p))
    resume p (.yield_ · v)
  | .yieldFrom v p => do
    checkSuspension e
    let v ← hexpr v
    resume p (.yieldFrom · v false)
  | .await_ v p => do
    checkSuspension e
    let v ← hexpr v
    resume p (.yieldFrom · v true)
  | .binOp a op b s => match ← hoistSeq [a, b] with
    | [a, b] => return .binOp a op b s
    | _ => bad
  | .unaryOp op a s => return .unaryOp op (← hoist a) s
  | .boolOp op es s => do
    match es with
    | [] => bad
    | [x] => hoist x
    | x :: rest =>
      let t ← fresh true
      let tt ← tmpT t
      emit (.assign #[tt] (← hexpr x))
      let b ← block do emit (.assign #[tt] (← hexpr (.boolOp op rest s)))
      let c ← expr (nm t)
      match op with
      | .and_ => emit (.ite c b default) b.susp
      | .or_ => emit (.ite c default b) b.susp
      return nm t
  | .compare a [(op, b)] s => do
    match ← hoistSeq [a, b] with
    | [a, b] => return .compare a [(op, b)] s
    | _ => bad
  | .compare a cs s => do
    -- `a < b < c` is `a < b and b < c`, with `b` evaluated once
    let mut parts := []
    let mut l := a
    let n := cs.length
    let mut i := 0
    for (op, b) in cs do
      i := i + 1
      if i == n then parts := parts ++ [Expr.compare l [(op, b)] s]
      else
        let t ← fresh true
        parts := parts ++ [Expr.compare l [(op, .namedExpr (nm t) b b.p)] s]
        l := nm t
    hoist (.boolOp .and_ parts s)
  | .call f args kws s => do
    let (fs, back) : List Expr × (List Expr → Expr) := match f with
      | .attribute o n p => if susp o || !(args.any susp || kws.any (susp ·.value)) then ([o], fun l => .attribute l.head! n p) else ([f], fun l => l.head!)
      | f => ([f], fun l => l.head!)
    let all ← hoistSeq (fs ++ args ++ kws.map (·.value))
    let r := all.drop 1
    let vs := r.drop args.length
    return .call (back all) (r.take args.length) ((kws.zip vs).map fun (k, v) => .mk k.name v k.p) s
  | .attribute o n s => return .attribute (← hoist o) n s
  | .subscript o i s => match ← hoistSeq [o, i] with
    | [o, i] => return .subscript o i s
    | _ => bad
  | .starred x s => return .starred (← hoist x) s
  | .ifExp c a b _ => do
    let c ← hexpr c
    let t ← fresh
    let tt ← tmpT t
    let x ← block do emit (.assign #[tt] (← hexpr a))
    let y ← block do emit (.assign #[tt] (← hexpr b))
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
  | .slice a b c s => do
    let f (x : Option Expr) := x.getD (.constant .none_ s)
    match ← hoistSeq [f a, f b, f c] with
    | [a, b, c] => return .slice a b c s
    | _ => bad
  | .fstring ps s => return .fstring (← hoistSeq ps) s
  | .formattedValue x c sp s => match sp with
    | some f => match ← hoistSeq [x, f] with
      | [x, f] => return .formattedValue x c f s
      | _ => bad
    | none => return .formattedValue (← hoist x) c none s
  | .namedExpr t v s => return .namedExpr t (← hoist v) s
  | .lambda_ a b p => do
    let ds ← hoistSeq (a.defaults ++ a.kwDefaults.filterMap id)
    let nd := a.defaults.length
    let rec backK : List (Option Expr) → List Expr → List (Option Expr)
      | some _ :: r, x :: xs => some x :: backK r xs
      | none :: r, xs => none :: backK r xs
      | _, _ => []
    return .lambda_ (.mk a.posOnlyArgs a.args a.varArg a.kwOnlyArgs (backK a.kwDefaults (ds.drop nd)) a.kwArg (ds.take nd)) b p
  | .listComp x gs s => hoistComp 1 (.list_ [] s) gs s fun t => return .call (.attribute t "append" s) [← hoist x] [] s
  | .setComp x gs s => hoistComp 2 (.set_ [] s) gs s fun t => return .call (.attribute t "add" s) [← hoist x] [] s
  | .dictComp k v gs s => hoistComp 3 (.dict [] s) gs s fun t => do
    match ← hoistSeq [k, v] with
    | [k, v] => return .call (.attribute t "__setitem__" s) [k, v] [] s
    | _ => bad
  | .generatorExp x gs s => match gs with
    | g :: r => return .generatorExp x (.mk g.target (← hoist g.iter) g.ifs g.isAsync :: r) s
    | [] => bad
  | _ => bad

/-- A comprehension containing suspensions becomes explicit loops filling a temporary. -/
partial def hoistComp (kind : Nat) (init : Expr) (gs : List Comprehension) (p : Sp) (add : Expr → CM Expr) : CM Expr := do
  let g :: _ := gs | err "empty comprehension" p
  let first ← container g.iter (hexpr g.iter)
  let s ← kid .func kind p
  let u ← unit
  if (← steOf s).coro && !u.isAsync && !((← read).topAwait && u.kind == .module) then
    if (← steOf u.ste).comp == 0 then err "asynchronous comprehension outside of an asynchronous function" p
  let t ← fresh true
  let f ← fresh
  emit (.assign #[← tmpT f] first)
  emit (.assign #[← tmpT t] (← expr init))
  let slots ← openComp s true
  let cells := (← unit).cells
  let rec go (outer : Bool) : List Comprehension → CM Unit
    | [] => do emit (.expr (← expr (← add (nm t))))
    | g :: r => do
      let it ← if outer then expr (nm f) else container g.iter (hexpr g.iter)
      if g.isAsync then asyncFor g.target it true (conds g.ifs (go false r)) (pure ()) p
      else
        let (tgt, post) ← targetS g.target
        let b ← block do post; conds g.ifs (go false r)
        emit (.for_ (pk g.iter.p) tgt it b default) b.susp
  let own := slots.filter (!cells.contains ·)
  if own.isEmpty then go true gs; closeComp
  else
    let body ← block (go true gs)
    closeComp
    -- its variables are gone, also when it raises; those that a function has captured live on in their cells
    let clear ← block do for i in own do emit (.assign #[.loc i] (.const .unbound))
    emit (.try_ body #[] default clear false) body.susp
  return nm t

/-- `async for`; `get` when `it` still has to be turned into an iterator. -/
partial def asyncFor (t : Expr) (it : E) (get : Bool) (body orelse : CM Unit) (p : Sp) : CM Unit := do
  let i ← fresh true
  let x ← fresh
  let done ← fresh true
  emit (.assign #[← tmpT i] (if get then .intr (pk p) .aiter #[it] else it))
  emit (.assign #[← tmpT done] (.const (.bool false)))
  let ie ← expr (nm i)
  let xt ← tmpT x
  let dt ← tmpT done
  let loop ← block do
    let b ← block (emit (.yieldFrom xt (.intr (pk p) .anext #[ie]) false) true)
    let h ← block do emit (.assign #[dt] (.const (.bool true))); emit .brk
    emit (.try_ b #[.mk (pk p) (some (.const (excT "StopAsyncIteration"))) none h] default default false) true
    let (tt, post) ← targetS t
    emit (.assign #[tt] (← expr (nm x)))
    post
    body
  let e ← block orelse
  -- the iterator goes with the loop, however that is left: before the `else` part, the handler or what follows
  let whole ← block (emit (.loop (.const (.bool true)) loop default) true)
  let clear ← block (emit (.assign #[← tmpT i] (.const .unbound)))
  emit (.try_ whole #[] default clear false) true
  if e.size > 0 then emit (.ite (← expr (nm done)) e default) e.susp

-- ------------------------------------------------------------
-- Statements
-- ------------------------------------------------------------

partial def stmts (ss : List Stmt) : CM Unit := ss.forM stmt

/-- Hoist, then compile. -/
partial def hexpr (e : Expr) : CM E := do expr (← hoist e)

partial def withItems (is_ : List WithItem) (body : CM Unit) (p : Sp) : CM Unit := do
  match is_ with
  | [] => body
  | i :: rest =>
    at_ i.contextExpr.p
    let c ← hexpr i.contextExpr
    let (t, post) ← match i.optionalVars with
      | some v => do
        let (t, post) ← targetS v
        pure (some (if v.p.l == i.contextExpr.p.l then t else .at_ (pk v.p) t), post)
      | none => pure (none, pure ())
    let b ← block (within .other (do post; withItems rest body p) p)
    emit (.with_ (pk i.contextExpr.p) c t b) b.susp

partial def asyncWith (is_ : List WithItem) (body : CM Unit) (p : Sp) : CM Unit := do
  match is_ with
  | [] => body
  | i :: rest =>
    at_ i.contextExpr.p
    let q := pk i.contextExpr.p
    let ex ← fresh true
    let aw ← fresh
    let ok ← fresh true
    let v ← fresh
    emit (.assign #[.seq q #[← tmpT ex, ← tmpT aw] none] (.intr q .aenter #[← hexpr i.contextExpr]))
    emit (.yieldFrom (← tmpT v) (← expr (nm aw)) true) true
    let okT ← tmpT ok
    emit (.assign #[okT] (.const (.bool true)))
    let exE ← expr (nm ex)
    let b ← block <| within .other (p := p) do
      match i.optionalVars with
      | some t => do
        let q := t.p
        let (t, post) ← targetS t
        emit (.assign #[if q.l == i.contextExpr.p.l then t else .at_ (pk q) t] (← expr (nm v)))
        post
      | none => emit (.expr (← expr (nm v)))
      asyncWith rest body p
    let exit (f : E) (args : Array E) (t : T) : CM Unit := do
      at_ i.contextExpr.p
      emit (.yieldFrom t (.intr q .aexit #[.callX q f args #[]]) true) true
    let h ← block do
      emit (.assign #[okT] (.const (.bool false)))
      let r ← fresh
      exit exE #[.star 0 (.intr 0 .excInfo #[])] (← tmpT r)
      emit (.ite (← expr (nm r)) default (.mk #[.raise none none] #[q] false))
    let inner ← block (emit (.try_ b #[.mk q (some (.const baseExcT)) none h] default default false) true)
    let fin ← block do
      -- `__aexit__` goes when it is called, and after an exception once that is dealt with
      let i ← tmpSlot ex
      let c ← block (exit (.take i) #[.const .none, .const .none, .const .none] .drop)
      let d ← block (emit (.assign #[.loc i] (.const .unbound)))
      emit (.ite (← expr (nm ok)) c d) true
    emit (.try_ inner #[] default fin false) true

/-- Store an annotation in `__annotations__`. -/
partial def annotate (n : String) (a : Expr) (p : Sp) : CM Unit := do
  let e ← match a with
    | .starred .. => annE a p
    | a => if (← read).future.annotations then annE a p else hexpr a
  let ns ← loadName "__annotations__" p
  emit (.assign #[.sub (pk p) ns (.const (mkText (← mangle n)))] e)

partial def inAsync (what : String) (p : Sp) : CM Unit := do
  let u ← unit
  if !u.isAsync && !((← read).topAwait && u.kind == .module) then err s!"'{what}' outside async function" p

partial def leaveLoop (what : String) (p : Sp) : CM Unit := do
  let rec go : List FB → CM Unit
    | [] => if what == "return" then pure () else err (if what == "break" then "'break' outside loop" else "'continue' not properly in loop") p
    | .loop :: r => if what == "return" then go r else pure ()
    | .other :: r => go r
    | .star :: _ => err "'break', 'continue' and 'return' cannot appear in an except* block" p
  go (← unit).fb

partial def stmt (s : Stmt) : CM Unit := do
  match s with
  | .expr e p => atE e p; do
    if (← read).interactive && (← unit).kind == .module then
      emit (.expr (.intr (pk e.p) .display #[← hexpr e]))
    else match e with
      | .constant .. => emit .pass
      | .yield_ v q => checkSuspension e; at_ q; emit (.yield_ .drop (← hexpr (v.getD (.constant .none_ q)))) true
      | .yieldFrom v q => checkSuspension e; at_ q; emit (.yieldFrom .drop (← hexpr v) false) true
      | .await_ v q => checkSuspension e; at_ q; emit (.yieldFrom .drop (← hexpr v) true) true
      | e => emit (.expr (← hexpr e))
  | .assign ts v p => atE v p; do
    let v ← back p (← hexpr v)
    if ts.any susp then
      let t ← fresh true
      emit (.assign #[← tmpT t] v)
      for x in ts do
        let x ← hoistTarget x
        emit (.assign #[← target x] (← expr (nm t)))
    else emit (.assign (← ts.toArray.mapM (target ·)) v)
  | .augAssign t op v p => at_ p; do
    let t ← hoistTarget t
    if susp v then
      -- the old value is read before suspending
      let t ← match t with
        | .attribute o n q => do
          let x ← fresh true
          emit (.assign #[← tmpT x] (← expr o))
          pure (Expr.attribute (nm x o.p) n q)
        | .subscript o i q => do
          let x ← fresh true
          let y ← fresh true
          emit (.assign #[← tmpT x] (← expr o))
          emit (.assign #[← tmpT y] (← expr i))
          pure (.subscript (nm x o.p) (nm y i.p) q)
        | t => pure t
      let old ← fresh
      let ot ← tmpT old
      emit (.assign #[ot] (← expr t))
      let v ← hexpr v
      emit (.aug ot op v 0)
      emit (.assign #[← target t] (← expr (nm old)))
    else
      let q := firstP t
      if q.l != p.l && q.l != 0 then at_ q
      let v ← back p (← arg v)
      let t ← target t
      emit (.aug t op v (S.backOf t))
  | .annAssign t a v simple p => (match v with | some v => atE v p | none => at_ p); do
    if v.isNone then modUnit ({ · with mixed := true })
    if let some v := v then
      let v ← back p (← hexpr v)
      let (t, post) ← targetS t
      emit (.assign #[t] v)
      post
    match t with
    | .name n q =>
      forbidden n q
      if simple && !(← unit).kind.isFn then annotate n a p
    | .attribute o n q =>
      forbidden n q
      if v.isNone then emit (.expr (← hexpr o))
    | .subscript o i _ => if v.isNone then emit (.expr (← hexpr o)); emit (.expr (← hexpr i))
    | _ => pure ()
    if !simple && !(← unit).kind.isFn && !(← read).future.annotations then emit (.expr (← hexpr a))
  | .return_ v p => (match v with | some v => atE v p | none => at_ p); do
    let u ← unit
    if !u.kind.isFn then err "'return' outside function" p
    let s ← steOf u.ste
    if v.isSome && (u.isAsync || s.coro) && s.gen then err "'return' with value in async generator" p
    leaveLoop "return" p
    let e ← match v with
      | some v => back p (← hexpr v)
      | none => constE .none
    emit (.ret e)
  | .delete ts p => (match ts with | [t] => atE t p | _ => at_ p); do
    let ts ← ts.mapM hoistTarget
    emit (.del (← ts.toArray.mapM (target · true)))
  | .raise_ e c p => (match e with | some e => atE e p | none => at_ p); do
    match ← hoistSeq (e.toList ++ c.toList) with
    | [] => emit (.raise none none)
    | [e] => emit (.raise (some (← back p (← expr e))) none)
    | e :: c :: _ => emit (.raise (some (← expr e)) (some (← expr c)))
  | .assert_ e m p => atE e e.p; do
    if let .tuple (_ :: _) _ := e then warn "assertion is always true, perhaps remove parentheses?" p
    if (← read).optimize == 0 then
      let c ← hexpr e
      match m with
      | some m =>
        if susp m then
          let b ← block do
            let m ← hexpr m
            emit (.assert (.const (.bool false)) (some m))
          emit (.ite c default b) b.susp
        else emit (.assert c (some (← expr m)))
      | none => emit (.assert c none)
  | .import_ as_ p => at_ p; do
    for a in as_ do
      let root := (a.name.splitOn ".").head!
      discard <| constE (.int 0); discard <| constE .none
      useName a.name
      if a.asName.isSome then for n in (a.name.splitOn ".").drop 1 do useName n
      emit (.import_ a.name a.asName.isSome (← storeName (a.asName.getD root) p))
  | .importFrom m as_ lvl p => at_ p; do
    if m == some "__future__" && lvl == 0 then
      let ok := match (← read).future.last with
        | some q => p.l < q.l || (p.l == q.l && p.c ≤ q.c)
        | none => false
      if !ok then err "from __future__ imports must occur at the beginning of the file" p
    discard <| constE (.int lvl)
    discard <| constE (.tuple (as_.map fun a => mkText a.name).toArray)
    useName (m.getD "")
    match as_ with
    | [⟨"*", _, _⟩] => emit (.importStar (m.getD "") lvl)
    | _ =>
      for a in as_ do useName a.name
      emit (.importFrom (m.getD "") lvl (← as_.toArray.mapM fun a => return (a.name, ← storeName (a.asName.getD a.name) p)))
  | .if_ c a b _ => atE c c.p; do
    let c ← hexpr c
    let a ← block (stmts a)
    let b ← block (stmts b)
    emit (.ite c a b) (a.susp || b.susp)
  | .while_ c b e p => atE c c.p; do
    if susp c then
      let stop ← fresh true
      let st ← tmpT stop
      emit (.assign #[st] (.const (.bool false)))
      let blk ← block do
        let c ← hexpr c
        emit (.ite c default (.mk #[.assign #[st] (.const (.bool true)), .cont] #[0, 0] false))
        within .loop (stmts b) p
      let e ← block (stmts e)
      emit (.loop (.un 0 .not_ (← expr (nm stop))) blk e) true
    else
      let c' ← expr c
      let b ← block (within .loop (stmts b) p)
      let e ← block (stmts e)
      emit (.loop c' b e) (b.susp || e.susp)
  | .for_ t it b e p => atE it it.p; do
    let i ← container it (hexpr it)
    let (t, post) ← targetS t
    let b ← block (within .loop (do post; stmts b) p)
    let e ← block (stmts e)
    emit (.for_ (pk it.p) t i b e) (b.susp || e.susp)
  | .asyncFor t it b e p => at_ it.p; do
    inAsync "async for" p
    asyncFor t (← hexpr it) true (within .loop (stmts b) p) (stmts e) it.p
  | .with_ is_ b p => withItems is_ (stmts b) p
  | .asyncWith is_ b p => do
    inAsync "async with" p
    asyncWith is_ (stmts b) p
  | .try_ b hs e f p =>
    if !f.isEmpty then modUnit ({ · with mixed := true })
    at_ p
    tryStmt b hs e f false p
  | .tryStar_ b hs e f p =>
    if !f.isEmpty then modUnit ({ · with mixed := true })
    at_ p
    tryStmt b hs e f true p
  | .functionDef f => funcDef f false
  | .asyncFunctionDef f => funcDef f true
  | .classDef c => classDef c
  | .global_ .. | .nonlocal_ .. => pure ()
  | .pass_ p => at_ p; emit .pass
  | .break_ p => at_ p; leaveLoop "break" p; emit .brk
  | .continue_ p => at_ p; leaveLoop "continue" p; emit .cont
  | .match_ e cs _ => at_ e.p; matchStmt e cs
  | .typeAlias n tps v p => at_ p; do
    let name := match n with | .name n _ => n | _ => ""
    let mk (ts : E) : CM E := do
      let s ← kid .alias 0 p
      return .intr (pk p) .typeAlias #[.const (mkText name), ts, ← lazyE s name v p]
    let e ← if tps.isEmpty then mk (.const .none) else withParams name tps #[] #[] p p.l none false mk
    emit (.assign #[← target n] e)

/-- Apply decorators, evaluated before `mk`, and bind the result. -/
partial def bindDef (name : String) (decos : List Expr) (p : Sp) (mk : CM E) : CM Unit := do
  let ds ← decos.mapM fun d => return (pk d.p, ← expr d)
  let e ← mk
  let e := if ds.isEmpty then e else .line (pk p) 0 e
  let e := ds.reverse.foldl (fun e (q, d) => .call q d #[e]) e
  let e := match ds with | [] => e | (q, _) :: _ => .line q (pk p) e
  emit (.assign #[← storeName name p] e)

partial def funcDef (f : FunctionDef) (isAsync : Bool) : CM Unit := do
  let p := f.p
  let line := match f.decos with | d :: _ => d.p.l | [] => p.l
  at_ { p with l := line }
  checkParams f.args
  let ps := f.args
  let generic := !f.tps.isEmpty
  let anns := if generic || (← read).future.annotations then [] else annsOf ps f.returns
  let all ← hoistSeq (f.decos ++ ps.defaults ++ ps.kwDefaults.filterMap id ++ anns)
  let nd := f.decos.length
  let np := ps.defaults.length
  let nk := (ps.kwDefaults.filter (·.isSome)).length
  let decos := all.take nd
  let rest := all.drop nd
  let anns := if generic || (← read).future.annotations then annsOf ps f.returns else rest.drop (np + nk)
  bindDef f.name decos p do
    let ds ← (rest.take np).toArray.mapM expr
    let kws := (rest.drop np).take nk
    let mut ks : Array (Option E) := #[]
    let mut left := kws
    for d in ps.kwDefaults do
      match d, left with
      | some _, x :: r => ks := ks.push (some (← expr x)); left := r
      | _, _ => ks := ks.push none
    if generic then
      -- defaults are computed outside and handed over
      let params := (Array.range (np + nk)).map fun i => s!".default{i}"
      let args := ds ++ ks.filterMap id
      withParams f.name f.tps params args p line none false fun ts => do
        let ds := (Array.range np).map fun i => E.loc i "" 0
        let mut ks' := #[]
        let mut i := np
        for k in ks do
          if k.isSome then ks' := ks'.push (some (E.loc i "" 0)); i := i + 1 else ks' := ks'.push none
        let ann ← annsE ps f.returns anns p
        let s ← kid .func 0 p
        let fe ← funcE s f.name ps (.inl f.body) isAsync p line ds ks' ann
        return .intr (pk p) .setParams #[fe, ts]
    else
      let ann ← annsE ps f.returns anns p
      let s ← kid .func 0 p
      funcE s f.name ps (.inl f.body) isAsync p line ds ks ann

/-- Do the statements of a module or class contain annotations? -/
partial def findAnn (ss : List Stmt) : Bool := ss.any fun s => match s with
  | .annAssign .. => true
  | .if_ _ a b _ | .while_ _ a b _ | .for_ _ _ a b _ | .asyncFor _ _ a b _ => findAnn a || findAnn b
  | .with_ _ b _ | .asyncWith _ b _ => findAnn b
  | .try_ b hs e f _ | .tryStar_ b hs e f _ => findAnn b || hs.any (findAnn ·.body) || findAnn e || findAnn f
  | .match_ _ cs _ => cs.any (findAnn ·.body)
  | _ => false

partial def classDef (c : ClassDef) : CM Unit := do
  let p := c.p
  let line := match c.decos with | d :: _ => d.p.l | [] => p.l
  at_ { p with l := line }
  let generic := !c.tps.isEmpty
  let mut seen : List String := []
  for k in c.keywords do
    if let some n := k.name then
      forbidden n k.p
      if seen.contains n then err s!"keyword argument repeated: {n}" k.p
      seen := n :: seen
  let inner := if generic then [] else c.bases ++ c.keywords.map (·.value)
  let all ← hoistSeq (c.decos ++ inner)
  let nd := c.decos.length
  let mk (bases : List Expr) (kws : List Expr) (ts : Option E) : CM E := do
    let s ← kid .cls 0 p
    let bs ← items bases p
    let ks ← (c.keywords.zip kws).toArray.mapM fun (k, v) => return (k.name, ← expr v)
    let qual ← qualOf c.name
    let optimize := (← read).optimize
    let (b, u) ← withUnit s c.name qual #[] false false do
      modUnit fun u => { u with priv := some c.name }
      at_ { p with l := line, el := line, c := 0, ec := 0 }
      emit (.assign #[.name "__module__"] (.name "__name__" none 0))
      for n in ["__name__", "__module__", "__qualname__"] do useName n
      emit (.assign #[.name "__qualname__"] (← constE (mkText qual)))
      if ts.isSome then emit (.assign #[.name "__type_params__"] (← loadName ".type_params" p))
      if findAnn c.body then emit .setupAnn
      if let .expr (.constant (.string d _) _) q :: _ := c.body then
        if optimize < 2 then at_ q; useName "__doc__"; emit (.assign #[.name "__doc__"] (← constE (mkText d)))
      stmts c.body
    let code ← finish u b p { name := "", qual := "", file := "", line }
    discard <| constE (mkText c.name)
    let bs := match ts with
      | some t => bs.push (.intr (pk p) .genericBase #[t])
      | none => bs
    return .cls code (pk p) bs ks
  bindDef c.name (all.take nd) p do
    if generic then
      withParams c.name c.tps #[] #[] p line (some c.name) true fun ts => mk c.bases (c.keywords.map (·.value)) (some ts)
    else mk ((all.drop nd).take c.bases.length) (all.drop (nd + c.bases.length)) none

partial def tryStmt (b : List Stmt) (hs : List ExceptHandler) (e f : List Stmt) (star : Bool) (p : Sp) : CM Unit := do
  let wrap (x : CM Unit) : CM Unit := if f.isEmpty then x else within .other x p
  let b ← block (wrap (within .other (stmts b) p))
  -- CPython compiles the `else` of a `try` before its handlers, that of `except*` after them: which error is said
  let first ← if star then pure default else block (wrap (stmts e))
  let n := hs.length
  let mut out := #[]
  let mut i := 0
  for h in hs do
    i := i + 1
    if h.type_.isNone && i < n then err "default 'except:' must be last" h.p
    at_ h.p
    let t ← h.type_.mapM expr
    let v ← h.name.mapM (storeName · h.p)
    out := out.push (H.mk (pk h.p) t v (← block (wrap (within .other (within (if star then .star else .other) (stmts h.body) p) p))))
  let e ← if star then block (wrap (stmts e)) else pure first
  let told := (← getSt).warnings.size
  let f ← block (if f.isEmpty then pure () else within .other (stmts f) p)
  -- CPython compiles the `finally` twice: after the block, and for an exception
  modSt fun s => { s with warnings := s.warnings ++ s.warnings.extract told s.warnings.size }
  at_ p
  emit (.try_ b out e f star) (b.susp || e.susp || f.susp || out.any fun (.mk _ _ _ b) => b.susp)

-- ------------------------------------------------------------
-- Pattern matching
-- ------------------------------------------------------------

partial def matchStmt (e : Expr) (cs : List MatchCase) : CM Unit := do
  let e ← hexpr e
  let n := cs.length
  if cs.any fun c => c.guard.any susp then
    -- guards that suspend: try the cases one after the other
    let v ← fresh true
    let done ← fresh true
    let dt ← tmpT done
    emit (.assign #[← tmpT v] e)
    emit (.assign #[dt] (.const (.bool false)))
    let mut i := 0
    for c in cs do
      i := i + 1
      let (p, _) ← pat c.pattern (c.guard.isSome || i == n)
      let body ← block do
        let run ← block do emit (.assign #[dt] (.const (.bool true))); stmts c.body
        match c.guard with
        | some g => let g ← hexpr g; emit (.ite g run default) run.susp
        | none => emit (.ite (.const (.bool true)) run default) run.susp
      let m := S.match_ (← expr (nm v)) #[.mk (pk c.pattern.p) p none body]
      emit (.ite (← expr (nm done)) default (.mk #[m] #[← curPosn] body.susp)) body.susp
  else
    let mut out := #[]
    let mut i := 0
    for c in cs do
      i := i + 1
      let (p, _) ← pat c.pattern (c.guard.isSome || i == n)
      let g ← c.guard.mapM expr
      out := out.push (C.mk (pk c.pattern.p) p g (← block (stmts c.body)))
    emit (.match_ e out) (out.any fun (.mk _ _ _ b) => b.susp)

/-- Pattern and the names it binds; `last` allows it to match anything. -/
partial def pat (q : MatchPattern) (last : Bool := true) : CM (P × List String) := do
  let store (n : String) (p : Sp) (bound : List String) : CM (T × List String) := do
    if bound.contains n then err s!"multiple assignments to name {strRepr n} in pattern" p
    return (← storeName n p, bound ++ [n])
  let many (ps : List MatchPattern) (bound : List String) : CM (Array P × List String) := do
    let mut out := #[]
    let mut b := bound
    for x in ps do
      let (y, ns) ← pat x
      if let some n := ns.find? (b.contains ·) then err s!"multiple assignments to name {strRepr n} in pattern" x.p
      out := out.push y
      b := b ++ ns
    return (out, b)
  match q with
  | .matchValue e p =>
    checkComplex e
    let e' ← expr e
    match e, e' with
    | .attribute .., _ | _, .const _ => return (.val (pk p) e', [])
    | _, _ => err "patterns may only match literals and attribute lookups" p
  | .matchSingleton c p => return (.val (pk p) (.const (constV c)), [])
  | .matchAs none none p =>
    if !last then err "wildcard makes remaining patterns unreachable" p
    return (.wild, [])
  | .matchAs none (some n) p =>
    if !last then err s!"name capture {strRepr n} makes remaining patterns unreachable" p
    let (t, b) ← store n p []
    return (.cap t none, b)
  | .matchAs (some r) n p =>
    let (r, b) ← pat r last
    match n with
    | some n => let (t, b) ← store n p b; return (.cap t (some r), b)
    | none => return (r, b)
  | .matchOr ps p =>
    let mut out := #[]
    let mut names := none
    let mut i := 0
    for x in ps do
      i := i + 1
      let (y, ns) ← pat x (last && i == ps.length)
      let sorted := ns.toArray.qsort (· < ·)
      match names with
      | none => names := some (sorted, ns)
      | some (s, _) => if s != sorted then err "alternative patterns bind different names" p
      out := out.push y
    return (.or out, (names.map (·.2)).getD [])
  | .matchSequence ps p =>
    if (ps.filter fun x => match x with | .matchStar .. => true | _ => false).length > 1 then err "multiple starred names in sequence pattern" p
    let (out, b) ← many ps []
    return (.seq (pk p) out, b)
  | .matchStar n p => match n with
    | some n => let (t, b) ← store n p []; return (.star (some t), b)
    | none => return (.star none, [])
  | .matchClass c ps ns kps p =>
    let mut seen := []
    for (n, k) in ns.zip kps do
      forbidden n p
      if seen.contains n then err s!"attribute name repeated in class pattern: {n}" k.p
      seen := n :: seen
    let c ← expr c
    let (a, b) ← many ps []
    let (k, b) ← many kps b
    return (.cls (pk p) c a ns.toArray k, b)
  | .matchMapping ks ps r p =>
    let mut keys := #[]
    let mut seen := PSet.empty
    for k in ks do
      checkComplex k
      let e ← expr k
      match k, e with
      | _, .const v =>
        match ← (do if ← setHas seen v then return none else return some (← setAdd seen v) : M (Option PSet)).toBaseIO with
        | .ok (some s) => seen := s
        | .ok none =>
          let t ← match ← (reprV v).toBaseIO with | .ok t => pure t | .error _ => pure "?"
          err s!"mapping pattern checks duplicate key ({t})" p
        | .error _ => pure ()
      | .attribute .., _ => pure ()
      | _, _ => err "mapping pattern keys may only match literals and attribute lookups" p
      keys := keys.push e
    let (out, b) ← many ps []
    match r with
    | some n => let (t, b) ← store n p b; return (.map (pk p) keys out (some t), b)
    | none => return (.map (pk p) keys out none, b)

end

/-- What a source file is compiled to. -/
inductive Mode where | exec | single
  deriving BEq

structure Options where
  file : String
  optimize : Nat := 0
  interactive : Bool := false
  topAwait : Bool := false
  /-- Features inherited from the code calling `compile`. -/
  annotations : Bool := false
  barry : Bool := false
  old : Nat := 0
  /-- Leave the symbol tables here as well. -/
  table : Option (Cell (Option Table)) := none
  origin : Option Origin := none
  /-- The tuples and frozen sets that are constants of a tree made by a program: the code gives these very objects. -/
  given : Array (Constant × Value) := #[]
  /-- Receives every code object, in order of creation. -/
  codes : Option (Cell (Array Code)) := none
  /-- Receives the warnings that came before an error. -/
  told : Option (Cell (Array (String × Sp))) := none

/-- Compile a module, or an expression; also returns the warnings to issue. -/
def program (body : List Stmt ⊕ Expr) (o : Options) : EIO Err (Code × Array (String × Sp)) := do
  let fut ← match body with
    | .inl ss => match Symtab.future ss with | .ok f => pure f | .error e => throw e
    | .inr _ => pure {}
  let fut := { fut with annotations := fut.annotations || o.annotations, barry := fut.barry || o.barry, old := o.old }
  let ss := match body with | .inl ss => ss | .inr e => [.expr e e.p]
  let table ← Symtab.build ss fut.annotations (← stackRoom 256)
  if let some r := o.table then r.set (some table)
  let env : Env := { table, file := o.file, future := fut, st := ← mkCell {}, optimize := o.optimize, interactive := o.interactive, topAwait := o.topAwait, origin := o.origin, given := o.given.foldr (fun (c, v) m => let h := shapeHash (constV c); m.insert h ((c, v) :: m.getD h [])) {}, collect := o.codes.isSome }
  let go : CM Code := do
    let (b, u) ← withUnit 0 "<module>" "<module>" #[] false false do
      match body with
      | .inl ss =>
        if findAnn ss then emit .setupAnn
        if !o.interactive then
          if let .expr (.constant (.string d _) _) p :: _ := ss then
            at_ p
            if o.optimize < 2 then emit (.assign #[.name "__doc__"] (← constE (mkText d)))
        -- an empty module has one line, numbered 0
        if ss.isEmpty then at_ { el := 1 }; emit .pass
        stmts ss
      | .inr e =>
        at_ e.p
        emit (.ret (← hexpr e))
    let kind : CodeKind := if o.topAwait && stmtsYield true ss then .coro else .plain
    finish u b { l := 1, el := 1 } { name := "", qual := "", file := "", line := 1, kind }
  let c ← try go.run env catch e =>
    if let some r := o.told then r.set (← env.st.get).warnings
    throw e
  if let some r := o.codes then r.set (← env.st.get).codes
  return (c, (← env.st.get).warnings)

end LeanPython.VM.Compile
