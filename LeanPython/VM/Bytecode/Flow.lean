/- Control flow graph and its optimizations: a port of CPython 3.12's `flowgraph.c`. -/
import LeanPython.VM.Bytecode.Op
import Std.Data.HashMap
set_option autoImplicit false

namespace LeanPython.VM.Bytecode.Flow
open Op

/-- Stands for a null pointer to a block. -/
def nil : Nat := 0xFFFFFFFF

structure CI where
  op : Nat
  arg : Nat := 0
  loc : Loc := {}
  target : Nat := nil
  except : Nat := nil
  deriving Inhabited

structure BB where
  label : Int := -1
  ins : Array CI := #[]
  next : Nat := nil
  depth : Int := -0x80000000
  offset : Nat := 0
  preds : Nat := 0
  handler : Bool := false
  lasti : Bool := false
  cold : Bool := false
  warm : Bool := false
  visited : Bool := false
  /-- Locals that may be unset on entry. -/
  unset : UInt64 := 0
  /-- Active handlers, innermost first. -/
  excs : List Nat := []
  deriving Inhabited

structure G where
  bs : Array BB := #[{}]
  entry : Nat := 0
  cur : Nat := 0
  label : Int := -1
  deriving Inhabited

abbrev FM := EStateM String G

@[inline] def bb (i : Nat) : FM BB := return (← get).bs[i]!
@[inline] def modB (i : Nat) (f : BB → BB) : FM Unit := modify fun g => { g with bs := g.bs.modify i f }
@[inline] def modI (b i : Nat) (f : CI → CI) : FM Unit := modB b fun x => { x with ins := x.ins.modify i f }
@[inline] def setOp (b i op : Nat) (arg : Nat := 0) : FM Unit := modI b i ({ · with op, arg })
def newBlock (b : BB := {}) : FM Nat := modifyGet fun g => (g.bs.size, { g with bs := g.bs.push b })
def BB.last? (b : BB) : Option CI := b.ins.back?
def BB.falls (b : BB) : Bool := match b.last? with
  | some i => !(isScopeExit i.op || isUncondJump i.op)
  | none => true
def BB.exits (b : BB) : Bool := b.last?.any (isScopeExit ·.op)

/-- Blocks in order. -/
def order : FM (Array Nat) := do
  let g ← get
  let mut out := #[]
  let mut i := g.entry
  while i != nil do
    out := out.push i
    i := g.bs[i]!.next
  return out

-- ============================================================
-- Construction
-- ============================================================

def startBlock : FM Unit := do
  let g ← get
  let b := g.bs[g.cur]!
  let ended ←
    if b.last?.any (isTerminator ·.op) then pure true
    else if g.label != -1 then
      if b.last?.isSome || b.label != -1 then pure true
      else
        modB g.cur ({ · with label := g.label })
        modify ({ · with label := -1 })
        pure false
    else pure false
  if ended then
    let n ← newBlock { label := g.label }
    modB g.cur ({ · with next := n })
    modify ({ · with cur := n, label := -1 })
def useLabel (l : Int) : FM Unit := do
  modify ({ · with label := l })
  startBlock
def addop (i : Instr) : FM Unit := do
  startBlock
  let g ← get
  modB g.cur fun b => { b with ins := b.ins.push { op := i.op, arg := i.arg, loc := i.loc } }

/-- Build the graph of `is_`; `labels` gives the position of every label (-1: unused). -/
def ofInstrs (is_ : Array Instr) (labels : Array Int) : FM Unit := do
  let mut at_ : Array Int := Array.replicate is_.size (-1)
  for h : l in [0:labels.size] do
    if labels[l] ≥ 0 then at_ := at_.set! labels[l].toNat l
  for h : i in [0:is_.size] do
    if at_[i]! ≥ 0 then useLabel at_[i]!
    let x := is_[i]
    if hasTarget x.op then
      let some o := labels[x.arg]? | throw "undefined label"
      if o < 0 || o.toNat ≥ is_.size then throw "undefined label"
      addop { x with arg := at_[o.toNat]!.toNat }
    else addop x

def maxLabel : FM Int := do
  let mut m : Int := -1
  for i in ← order do m := max m (← bb i).label
  return m

def targets : FM Unit := do
  let bs ← order
  let mut map : Array Nat := Array.replicate ((← maxLabel) + 1).toNat nil
  for i in bs do
    let l := (← bb i).label
    if l ≥ 0 then map := map.set! l.toNat i
  for i in bs do
    for h : j in [0:(← bb i).ins.size] do
      let x := (← bb i).ins[j]!
      if hasTarget x.op then
        let t := map[x.arg]?.getD nil
        if t == nil then throw "undefined label"
        modI i j ({ · with target := t })

def clearVisited : FM Unit := do for i in ← order do modB i ({ · with visited := false })

/-- Find the handler of every instruction. -/
def exceptions : FM Unit := do
  for i in ← order do
    for x in (← bb i).ins do if isBlockPush x.op then modB x.target ({ · with handler := true })
  clearVisited
  let e := (← get).entry
  let mut todo := [e]
  modB e ({ · with visited := true, excs := [] })
  let visit (t : Nat) (st : List Nat) : FM Bool := do
    if (← bb t).visited then return false
    modB t ({ · with visited := true, excs := st })
    return true
  repeat
    let i :: rest := todo | break
    todo := rest
    let b ← bb i
    let mut st := b.excs
    let mut ins := b.ins
    for h : j in [0:b.ins.size] do
      let x := b.ins[j]
      if isBlockPush x.op then
        if ← visit x.target st then todo := x.target :: todo
        if x.op == SETUP_WITH || x.op == SETUP_CLEANUP then modB x.target ({ · with lasti := true })
        st := x.target :: st
      else if x.op == POP_BLOCK then
        if st.isEmpty then throw "malformed control flow graph."
        st := st.tail
      else
        let top := st.head?.getD nil
        if isJump x.op then
          ins := ins.modify j ({ · with except := top })
          if ← visit x.target st then todo := x.target :: todo
        else
          let n := st.length
          ins := ins.modify j fun y => { y with except := top, arg := if y.op == YIELD_VALUE then n else y.arg }
    modB i ({ · with ins })
    let b ← bb i
    if b.falls && b.next != nil then
      if ← visit b.next st then todo := b.next :: todo

-- ============================================================
-- Optimizations
-- ============================================================

partial def skipEmpty (i : Nat) : FM Nat := do
  if i == nil then return nil
  let b ← bb i
  if b.ins.isEmpty then skipEmpty b.next else return i

def dropEmpty : FM Unit := do
  let mut at_ := (← get).entry
  while at_ != nil do
    let n ← skipEmpty (← bb at_).next
    modB at_ ({ · with next := n })
    at_ := n
  let e ← skipEmpty (← get).entry
  modify ({ · with entry := e })
  let mut lbl := (← maxLabel) + 1
  for i in ← order do
    for j in [0:(← bb i).ins.size] do
      let x := (← bb i).ins[j]!
      if hasTarget x.op then
        let t ← skipEmpty x.target
        if t == nil then throw "malformed control flow graph."
        if t != x.target then
          if (← bb t).label == -1 then
            let l := lbl
            modB t ({ · with label := l })
            lbl := lbl + 1
          let l := (← bb t).label
          modI i j ({ · with target := t, arg := l.toNat })

def dropNops (i : Nat) : FM Unit := do
  let b ← bb i
  if !b.ins.any (·.op == NOP) then return
  let n := b.ins.size
  let mut ins := b.ins
  let mut out : Array CI := #[]
  let mut prev : Int := -1
  for j in [0:n] do
    let x := ins[j]!
    let l := x.loc.l
    if x.op == NOP then
      if l < 0 then continue
      if prev == l then continue
      if j + 1 < n then
        let nl := ins[j + 1]!.loc.l
        if nl == l then continue
        if nl < 0 then
          ins := ins.modify (j + 1) ({ · with loc := x.loc })
          continue
      else
        let t ← skipEmpty b.next
        if t != nil then
          let mut loc := noLoc
          for y in (← bb t).ins do
            if y.op == NOP && y.loc.l == -1 then continue
            loc := y.loc
            break
          if l == loc.l then continue
    out := out.push x
    prev := l
  let r := out
  modB i ({ · with ins := r })

def dropPairs : FM Unit := do
  let mut done := false
  while !done do
    done := true
    -- previous instruction, unless control may come from elsewhere
    let mut prev : Option (Nat × Nat) := none
    for i in ← order do
      dropNops i
      if (← bb i).label != -1 then prev := none
      for j in [0:(← bb i).ins.size] do
        let x := (← bb i).ins[j]!
        if let some (pi, pj) := prev then
          let q := (← bb pi).ins[pj]!
          if x.op == POP_TOP && (q.op == LOAD_CONST || q.op == COPY && q.arg == 1) then
            setOp pi pj NOP
            setOp i j NOP
            done := false
        prev := some (i, j)
      if let some (pi, pj) := prev then
        if isJump (← bb pi).ins[pj]!.op then prev := none
      if !(← bb i).falls then prev := none

def dropJumps : FM Unit := do
  for i in ← order do
    let b ← bb i
    if let some x := b.last? then
      if isUncondJump x.op && x.target == b.next then setOp i (b.ins.size - 1) NOP

def inlineExits (i : Nat) : FM Unit := do
  let b ← bb i
  let some x := b.last? | return
  if !isUncondJump x.op then return
  let t ← bb x.target
  if t.exits && t.ins.size ≤ 4 then
    setOp i (b.ins.size - 1) NOP
    modB i fun b => { b with ins := b.ins ++ t.ins }

abbrev Consts := Array K

/-- Replace a run of `SWAP`s by a shorter one; returns the index of its last instruction. -/
def swaptimize (b : Nat) (ix : Nat) : FM Nat := do
  let ins := (← bb b).ins
  let mut depth := ins[ix]!.arg
  let mut len := 1
  let mut more := false
  while ix + len < ins.size do
    let x := ins[ix + len]!
    if x.op == SWAP then
      depth := max depth x.arg
      more := true
    else if x.op != NOP then break
    len := len + 1
  if !more then return ix
  let mut st : Array Int := (Array.range depth).map Int.ofNat
  for k in [0:len] do
    let x := ins[ix + k]!
    if x.op == SWAP then
      let top := st[0]!
      st := (st.set! 0 st[x.arg - 1]!).set! (x.arg - 1) top
  let mut cur : Int := len - 1
  for i in [0:depth] do
    if st[i]! == -1 || st[i]! == i then continue
    let mut j := i
    repeat
      if j != 0 then
        setOp b (ix + cur.toNat) SWAP (j + 1)
        cur := cur - 1
      if st[j]! == -1 then break
      let n := st[j]!.toNat
      st := st.set! j (-1)
      j := n
  while cur ≥ 0 do
    setOp b (ix + cur.toNat) NOP
    cur := cur - 1
  return ix + len - 1

def swappable (op : Nat) : Bool := op == STORE_FAST || op == STORE_FAST_MAYBE_NULL || op == POP_TOP
def storesTo (x : CI) : Int := if x.op == STORE_FAST || x.op == STORE_FAST_MAYBE_NULL then x.arg else -1
def nextSwappable (ins : Array CI) (i : Nat) (line : Int) : Option Nat := Id.run do
  for k in [i + 1:ins.size] do
    let x := ins[k]!
    if line ≥ 0 && x.loc.l != line then return none
    if x.op == NOP then continue
    return if swappable x.op then some k else none
  return none

/-- Apply `SWAP`s by exchanging instructions, going back from `i`. -/
def staticSwaps (b : Nat) (i : Nat) : FM Unit := do
  for d in [0:i + 1] do
    let i := i - d
    let ins := (← bb b).ins
    let sw := ins[i]!
    if sw.op != SWAP then
      if sw.op == NOP || swappable sw.op then continue
      return
    let some j := nextSwappable ins i (-1) | return
    let mut k := j
    let line := ins[j]!.loc.l
    for _ in [1:sw.arg] do
      let some n := nextSwappable ins k line | return
      k := n
    let sj := storesTo ins[j]!
    let sk := storesTo ins[k]!
    if sj ≥ 0 || sk ≥ 0 then
      if sj == sk then return
      for m in [j + 1:k] do
        let s := storesTo ins[m]!
        if s ≥ 0 && (s == sj || s == sk) then return
    setOp b i NOP
    let (x, y) := (ins[j]!, ins[k]!)
    modI b j fun _ => y
    modI b k fun _ => x

/-- Jump straight to where the jump `t` goes; tells whether that was done. -/
def thread (b i : Nat) (t : CI) (op : Nat) : FM Bool := do
  let x := (← bb b).ins[i]!
  if (x.loc.l == t.loc.l || t.loc.l == -1) && x.target != t.target then
    modI b i ({ · with target := t.target, op })
    return true
  return false

def K.truthy : K → Bool
  | .none_ => false
  | .bool b => b
  | .int n => n != 0
  | .float x => Float.ofBits x != 0
  | .complex a b => Float.ofBits a != 0 || Float.ofBits b != 0
  | .str s => !s.isEmpty
  | .bytes b => b.size != 0
  | .tuple xs | .fset xs => !xs.isEmpty
  | _ => true

def optimizeBlock (b : Nat) (cs : Consts) : FM Consts := do
  let mut cs := cs
  let mut op := 0
  let mut arg := 0
  let mut target : CI := { op := NOP }
  let mut i := 0
  while i < (← bb b).ins.size do
    let x := (← bb b).ins[i]!
    if !(op == LOAD_CONST && x.op == COPY && x.arg == 1) then
      op := x.op
      arg := x.arg
      if hasTarget op then
        let some t := (← bb x.target).ins[0]? | throw "malformed control flow graph."
        target := t
      else target := { op := NOP }
    let nextI := (← bb b).ins[i + 1]?
    let next := (nextI.map (·.op)).getD 0
    if op == LOAD_CONST then
      let some c := cs[arg]? | throw "Internal error: failed to get value of a constant"
      if next == POP_JUMP_IF_FALSE || next == POP_JUMP_IF_TRUE then
        setOp b i NOP
        if K.truthy c == (next == POP_JUMP_IF_TRUE) then modI b (i + 1) ({ · with op := JUMP })
        else setOp b (i + 1) NOP
      else if next == IS_OP then
        let j := (((← bb b).ins[i + 2]?).map (·.op)).getD 0
        if c matches .none_ then
          if j == POP_JUMP_IF_FALSE || j == POP_JUMP_IF_TRUE then
            let na := (nextI.map (·.arg)).getD 0
            setOp b i NOP
            setOp b (i + 1) NOP
            let e := na ^^^ (if j == POP_JUMP_IF_FALSE then 1 else 0)
            modI b (i + 2) ({ · with op := if e != 0 then POP_JUMP_IF_NOT_NONE else POP_JUMP_IF_NONE })
      else if next == RETURN_VALUE then
        setOp b i NOP
        i := i + 1
        setOp b i RETURN_CONST arg
    else if op == BUILD_TUPLE then
      if next == UNPACK_SEQUENCE && (nextI.map (·.arg)) == some arg && 1 ≤ arg && arg ≤ 3 then
        setOp b i NOP
        if arg == 1 then setOp b (i + 1) NOP else modI b (i + 1) ({ · with op := SWAP })
        i := i + 1
        continue
      if i ≥ arg then
        let ins := (← bb b).ins
        let first := i - arg
        if (List.range arg).all fun k => hasConst ins[first + k]!.op then
          let mut xs := []
          for k in [0:arg] do
            let y := ins[first + k]!
            if y.op != LOAD_CONST then throw "Internal error: failed to get value of a constant"
            xs := cs[y.arg]! :: xs
          let new := K.tuple xs.reverse
          let at_ ← match cs.findIdx? (· == new) with
            | some k => pure k
            | none =>
              cs := cs.push new
              pure (cs.size - 1)
          for k in [0:arg] do setOp b (first + k) NOP
          setOp b i LOAD_CONST at_
    else if op == POP_JUMP_IF_NOT_NONE || op == POP_JUMP_IF_NONE || op == POP_JUMP_IF_FALSE || op == POP_JUMP_IF_TRUE || op == JUMP then
      if target.op == JUMP then
        if ← thread b i target (if op == POP_JUMP_IF_NOT_NONE || op == POP_JUMP_IF_NONE then x.op else op) then continue
    else if op == SWAP then
      if arg == 1 then setOp b i NOP
      else
        i ← swaptimize b i
        staticSwaps b i
    else if op == PUSH_NULL then
      if let some y := nextI then
        if y.op == LOAD_GLOBAL && y.arg &&& 1 == 0 then
          setOp b i NOP
          modI b (i + 1) fun y => { y with arg := y.arg ||| 1 }
    i := i + 1
  return cs

def reachable : FM Unit := do
  clearVisited
  let e := (← get).entry
  modB e ({ · with preds := 1 })
  let mut st := [e]
  repeat
    let i :: rest := st | break
    st := rest
    modB i ({ · with visited := true })
    let b ← bb i
    if b.next != nil && b.falls then
      if !(← bb b.next).visited then st := b.next :: st
      modB b.next fun b => { b with preds := b.preds + 1 }
    for x in b.ins do
      if hasTarget x.op then
        if !(← bb x.target).visited then st := x.target :: st
        modB x.target fun b => { b with preds := b.preds + 1 }

def optimize (cs : Consts) : FM Consts := do
  for i in ← order do
    let ins := (← bb i).ins
    for h : j in [0:ins.size] do
      if isTerminator ins[j].op && j + 1 != ins.size then throw "malformed control flow graph."
  dropEmpty
  let bs ← order
  bs.forM inlineExits
  let mut cs := cs
  for i in bs do cs ← optimizeBlock i cs
  dropPairs
  bs.forM inlineExits
  reachable
  for i in bs do if (← bb i).preds == 0 then modB i ({ · with ins := #[] })
  bs.forM dropNops
  dropEmpty
  dropJumps
  return cs

def unusedConsts (cs : Consts) : FM Consts := do
  if cs.isEmpty then return cs
  let mut used := (Array.replicate cs.size false).set! 0 true
  let bs ← order
  for i in bs do for x in (← bb i).ins do if hasConst x.op then used := used.set! x.arg true
  if used.all id then return cs
  let mut map := Array.replicate cs.size 0
  let mut out := #[]
  for h : k in [0:cs.size] do
    if used[k]! then
      map := map.set! k out.size
      out := out.push cs[k]
  let m := map
  for i in bs do modB i fun b => { b with ins := b.ins.map fun x => if hasConst x.op then { x with arg := m[x.arg]! } else x }
  return out

/-- Use `LOAD_FAST_CHECK` for the locals that may be unset. -/
def checkLocals (nlocals nparams : Nat) : FM Unit := do
  if nlocals == 0 then return
  let clears (op : Nat) := op == DELETE_FAST || op == LOAD_FAST_AND_CLEAR || op == STORE_FAST_MAYBE_NULL
  if nlocals > 64 then
    let mut st : Array Nat := Array.replicate (nlocals - 64) 0
    let mut no := 0
    for i in ← order do
      no := no + 1
      for j in [0:(← bb i).ins.size] do
        let x := (← bb i).ins[j]!
        if x.arg < 64 then continue
        if clears x.op then st := st.set! (x.arg - 64) (no - 1)
        else if x.op == STORE_FAST then st := st.set! (x.arg - 64) no
        else if x.op == LOAD_FAST then
          if st[x.arg - 64]! != no then modI i j ({ · with op := LOAD_FAST_CHECK })
          st := st.set! (x.arg - 64) no
  let n := min nlocals 64
  clearVisited
  let push (stack : List Nat) (i : Nat) (mask : UInt64) : FM (List Nat) := do
    let b ← bb i
    let both := b.unset ||| mask
    if both == b.unset then return stack
    modB i ({ · with unset := both, visited := true })
    return if b.visited then stack else i :: stack
  let scan (stack : List Nat) (i : Nat) : FM (List Nat) := do
    let mut stack := stack
    let mut mask := (← bb i).unset
    for j in [0:(← bb i).ins.size] do
      let x := (← bb i).ins[j]!
      if x.except != nil then stack ← push stack x.except mask
      if x.arg ≥ 64 then continue
      let bit : UInt64 := (1 : UInt64) <<< x.arg.toUInt64
      if clears x.op then mask := mask ||| bit
      else if x.op == STORE_FAST || x.op == LOAD_FAST_CHECK then mask := mask &&& ~~~bit
      else if x.op == LOAD_FAST then
        if mask &&& bit != 0 then modI i j ({ · with op := LOAD_FAST_CHECK })
        mask := mask &&& ~~~bit
    let b ← bb i
    if b.next != nil && b.falls then stack ← push stack b.next mask
    if let some x := b.last? then
      if isJump x.op then stack ← push stack x.target mask
    return stack
  let mut start : UInt64 := 0
  for k in [nparams:n] do start := start ||| ((1 : UInt64) <<< k.toUInt64)
  let mut stack ← push [] (← get).entry start
  for i in ← order do stack ← scan stack i
  repeat
    let i :: rest := stack | break
    modB i ({ · with visited := false })
    stack ← scan rest i

/-- Move the code of the handlers to the end. -/
def coldToEnd : FM Unit := do
  let e := (← get).entry
  if (← bb e).next == nil then return
  let follow (start : List Nat) (mark : Nat → FM Unit) (skip : BB → Bool) : FM Unit := do
    let mut st := start
    repeat
      let i :: rest := st | break
      st := rest
      mark i
      let b ← bb i
      let mut next := #[]
      if b.next != nil && b.falls then next := next.push b.next
      for x in b.ins do if isJump x.op then next := next.push x.target
      for t in next do
        let c ← bb t
        if !c.visited && !skip c then
          modB t ({ · with visited := true })
          st := t :: st
  clearVisited
  modB e ({ · with visited := true })
  follow [e] (fun i => modB i ({ · with warm := true })) fun _ => false
  clearVisited
  let mut hs := []
  for i in ← order do
    if (← bb i).handler then
      hs := i :: hs
      modB i ({ · with visited := true })
  follow hs (fun i => modB i ({ · with cold := true })) (·.warm)
  let mut lbl := (← maxLabel) + 1
  for i in ← order do
    let b ← bb i
    if b.cold && b.falls && b.next != nil then
      let n ← bb b.next
      if n.warm then
        if n.label == -1 then
          let l := lbl
          modB b.next ({ · with label := l })
          lbl := lbl + 1
        let l := (← bb b.next).label.toNat
        let j ← newBlock { cold := true, next := b.next, ins := #[{ op := JUMP, arg := l, target := b.next }] }
        modB i ({ · with next := j })
  let bs ← order
  let mut warm := #[]
  let mut cold := #[]
  for i in bs do if (← bb i).cold then cold := cold.push i else warm := warm.push i
  if warm[0]? != some e then throw "malformed control flow graph."
  let all := warm ++ cold
  for h : k in [0:all.size] do modB all[k] ({ · with next := all[k + 1]?.getD nil })
  if !cold.isEmpty then dropJumps

def exitsUnknown (b : BB) : Bool := b.exits && b.ins.all fun x => x.loc.l < 0

def lineNumbers (first : Int) : FM Unit := do
  let mut lbl := (← maxLabel) + 1
  let mut at_ := (← get).entry
  while at_ != nil do
    let b ← bb at_
    if let some x := b.last? then
      if isJump x.op then
        let t ← bb x.target
        if exitsUnknown t && t.preds > 1 then
          let n ← newBlock { ins := t.ins.modify 0 ({ · with loc := x.loc }), preds := 1, next := t.next, label := lbl }
          modI at_ (b.ins.size - 1) ({ · with target := n })
          modB x.target fun b => { b with preds := b.preds - 1, next := n }
          lbl := lbl + 1
    at_ := (← bb at_).next
  let bs ← order
  for i in bs do
    let b ← bb i
    if b.falls && b.next != nil then
      if let some x := b.last? then
        if exitsUnknown (← bb b.next) then modI b.next 0 ({ · with loc := x.loc })
  for i in bs do
    let b ← bb i
    let some x := b.last? | continue
    let mut prev := noLoc
    let mut ins := b.ins
    for h : j in [0:b.ins.size] do
      if b.ins[j].loc.l < 0 then
        let p := prev
        ins := ins.modify j ({ · with loc := p })
      else prev := b.ins[j].loc
    let r := ins
    modB i ({ · with ins := r })
    let p := prev
    let give (t : Nat) : FM Unit := do
      let c ← bb t
      if c.preds == 1 && c.ins[0]?.any (·.loc.l < 0) then modI t 0 ({ · with loc := p })
    if b.falls && b.next != nil then give b.next
    if isJump x.op then give x.target
  let mut line := first
  for i in bs do
    let some x := (← bb i).last? | continue
    if x.loc.l < 0 then
      if x.op == RETURN_VALUE then
        let l := line
        modB i fun b => { b with ins := b.ins.map fun x => { x with loc := { x.loc with l } } }
    else line := x.loc.l

/-- `_PyCfg_OptimizeCodeUnit` -/
def optimizeUnit (cs : Consts) (nlocals nparams : Nat) (first : Int) : FM Consts := do
  targets
  exceptions
  let cs ← optimize cs
  let cs ← unusedConsts cs
  checkLocals nlocals nparams
  coldToEnd
  lineNumbers first
  return cs

-- ============================================================
-- Towards the final instructions
-- ============================================================

def stackDepth (gen : Bool) : FM Nat := do
  for i in ← order do modB i ({ · with depth := -0x80000000 })
  let e := (← get).entry
  let mut top : Int := 0
  let push (st : List Nat) (i : Nat) (d : Int) : FM (List Nat) := do
    let b ← bb i
    if b.depth < d && b.depth < 100 then
      modB i ({ · with depth := d })
      return i :: st
    return st
  let mut st ← push [] e (if gen then 1 else 0)
  repeat
    let i :: rest := st | break
    st := rest
    let b ← bb i
    let mut d := b.depth
    let mut next := b.next
    for x in b.ins do
      let some f := stackEffect x.op x.arg 0 | throw s!"compiler PyCompile_OpcodeStackEffectWithJump(opcode={x.op}, arg={x.arg}) failed"
      let n := d + f
      top := max top n
      if hasTarget x.op then
        let some f := stackEffect x.op x.arg 1 | throw "invalid stack effect"
        top := max top (d + f)
        st ← push st x.target (d + f)
      d := n
      if isUncondJump x.op || isScopeExit x.op then
        next := nil
        break
    if next != nil then
      st ← push st next d
  return top.toNat

def real (x : CI) : CI :=
  if isBlockPush x.op || x.op == POP_BLOCK then { x with op := NOP, arg := 0 }
  else if x.op == STORE_FAST_MAYBE_NULL then { x with op := STORE_FAST } else x

def realOps : FM Unit := do
  let bs ← order
  for i in bs do
    modB i fun b => { b with ins := b.ins.map real }
  bs.forM dropNops

def resolveJumps : FM Unit := do
  clearVisited
  let mut at_ := (← get).entry
  while at_ != nil do
    modB at_ ({ · with visited := true })
    let b ← bb at_
    if let some x := b.last? then
      if isJump x.op then
        let j := b.ins.size - 1
        let fwd := !(← bb x.target).visited
        if x.op == JUMP then modI at_ j ({ · with op := if fwd then JUMP_FORWARD else JUMP_BACKWARD })
        else if x.op == JUMP_NO_INTERRUPT then modI at_ j ({ · with op := if fwd then JUMP_FORWARD else JUMP_BACKWARD_NO_INTERRUPT })
        else if !fwd then
          let rev := if x.op == POP_JUMP_IF_NOT_NONE then POP_JUMP_IF_NONE else if x.op == POP_JUMP_IF_NONE then POP_JUMP_IF_NOT_NONE
            else if x.op == POP_JUMP_IF_FALSE then POP_JUMP_IF_TRUE else if x.op == POP_JUMP_IF_TRUE then POP_JUMP_IF_FALSE else 0
          if rev == 0 then throw "malformed control flow graph."
          let l := (← bb x.target).label.toNat
          let n ← newBlock { ins := #[{ op := JUMP, arg := l, loc := x.loc, target := x.target }], cold := b.cold, next := b.next }
          modI at_ j ({ · with op := rev, target := b.next })
          modB at_ ({ · with next := n })
    at_ := (← bb at_).next
  let bs ← order
  let mut again := true
  while again do
    let mut tot := 0
    for i in bs do
      let t := tot
      modB i ({ · with offset := t })
      tot := (← bb i).ins.foldl (fun n x => n + instrSize x.op x.arg) tot
    again := false
    for i in bs do
      let b ← bb i
      let mut off := b.offset
      for h : j in [0:b.ins.size] do
        let x := b.ins[j]
        let sz := instrSize x.op x.arg
        off := off + sz
        if isJump x.op then
          let t := (← bb x.target).offset
          let a := if t < off then off - t else t - off
          modI i j ({ · with arg := a })
          if instrSize x.op a != sz then again := true

/-- The instructions in order, with their handlers. -/
def toInstrs : FM (Array Instr) := do
  let mut out := #[]
  for i in ← order do
    for x in (← bb i).ins do
      let handler ← if x.except == nil then pure none else do
        let h ← bb x.except
        pure (some (h.offset, h.depth, h.lasti))
      out := out.push { op := x.op, arg := x.arg, loc := x.loc, handler }
  return out

end LeanPython.VM.Bytecode.Flow
