/- From the instructions of a scope to the fields of a code object: a port of CPython 3.12's `assemble.c`
and of the end of `compile.c`. -/
import LeanPython.VM.Bytecode.Flow
set_option autoImplicit false

namespace LeanPython.VM.Bytecode
open Op
open Std (HashMap)

/-- Numbered names. -/
structure Names where
  arr : Array String := #[]
  map : HashMap String Nat := {}
  deriving Inhabited
def Names.add (t : Names) (n : String) : Nat × Names :=
  match t.map[n]? with
  | some i => (i, t)
  | none => (t.arr.size, { arr := t.arr.push n, map := t.map.insert n t.arr.size })

structure Meta where
  name : String
  qual : String
  argc : Nat
  posonly : Nat
  kwonly : Nat
  flags : Nat
  first : Nat
  vars : Names
  cells : Names
  frees : Names
  hidden : HashMap String Bool
  names : Array String
  consts : Array K
  nparams : Nat

structure Code where
  name : String := ""
  qual : String := ""
  argc : Nat := 0
  posonly : Nat := 0
  kwonly : Nat := 0
  flags : Nat := 0
  first : Nat := 0
  stack : Nat := 0
  code : ByteArray := .empty
  lines : ByteArray := .empty
  excs : ByteArray := .empty
  consts : Array K := #[]
  names : Array String := #[]
  /-- Variables, with their kinds: 32 local, 64 cell, 128 free, 16 hidden. -/
  locals : Array (String × Nat) := #[]
  deriving Inhabited

namespace Asm

def varint (out : ByteArray) (n : Nat) : ByteArray := Id.run do
  let mut out := out
  let mut n := n
  while n ≥ 64 do
    out := out.push (64 ||| (n % 64).toUInt8)
    n := n / 64
  return out.push n.toUInt8
def svarint (out : ByteArray) (n : Int) : ByteArray := varint out (if n < 0 then n.natAbs * 2 + 1 else n.toNat * 2)

/-- One entry of the location table; also returns the line it leaves. -/
def entry (out : ByteArray) (line : Int) (l : Loc) (size : Nat) : ByteArray × Int :=
  let first (code : Nat) := out.push (128 ||| (code * 8) ||| (size - 1)).toUInt8
  if l.l == -1 then (first 15, line) else
  let d := l.l - line
  if (l.c < 0 || l.ec < 0) && (l.el == l.l || l.el < 0) then (svarint (first 13) d, l.l)
  else if l.c ≥ 0 && l.ec ≥ 0 && l.el == l.l && d == 0 && l.c < 80 && l.ec - l.c < 16 && l.ec ≥ l.c then
    ((first (l.c.toNat / 8)).push ((l.c.toNat % 8) * 16 + (l.ec - l.c).toNat).toUInt8, line)
  else if l.c ≥ 0 && l.ec ≥ 0 && l.el == l.l && d ≥ 0 && d < 3 && l.c < 128 && l.ec < 128 then
    (((first (10 + d.toNat)).push l.c.toNat.toUInt8).push l.ec.toNat.toUInt8, l.l)
  else (varint (varint (varint (svarint (first 14) d) (l.el - l.l).toNat) (l.c + 1).toNat) (l.ec + 1).toNat, l.l)

def locations (is_ : Array Instr) (first : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut line : Int := first
  let mut loc := noLoc
  let mut size := 0
  let flush (out : ByteArray) (line : Int) (loc : Loc) (size : Nat) : ByteArray × Int := Id.run do
    let mut r := (out, line)
    let mut size := size
    while size > 8 do
      r := entry r.1 r.2 loc 8
      size := size - 8
    return if size == 0 then r else entry r.1 r.2 loc size
  for i in is_ do
    if i.loc != loc then
      let r := flush out line loc size
      out := r.1
      line := r.2
      loc := i.loc
      size := 0
    size := size + instrSize i.op i.arg
  return (flush out line loc size).1

def item (out : ByteArray) (n : Nat) (first : Bool) : ByteArray := Id.run do
  let mut out := out
  let mut msb : UInt8 := if first then 128 else 0
  for s in [24, 18, 12, 6] do
    if n ≥ 1 <<< s then
      out := out.push (((n >>> s) &&& 63).toUInt8 ||| 64 ||| msb)
      msb := 0
  return out.push ((n &&& 63).toUInt8 ||| msb)

def handlers (is_ : Array Instr) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut cur : Option (Nat × Int × Bool) := none
  let mut start := 0
  let mut at_ := 0
  let flush (out : ByteArray) (cur : Option (Nat × Int × Bool)) (start stop : Nat) : ByteArray :=
    match cur with
    | none => out
    | some (t, d, lasti) =>
      let d := (d - 1 - (if lasti then 1 else 0)).toNat
      item (item (item (item out start true) (stop - start) false) t false) (d * 2 + (if lasti then 1 else 0)) false
  for i in is_ do
    if i.handler.map (·.1) != cur.map (·.1) then
      out := flush out cur start at_
      start := at_
      cur := i.handler
    at_ := at_ + instrSize i.op i.arg
  return flush out cur start at_

def bytes (is_ : Array Instr) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in is_ do
    for s in [24, 16, 8] do
      if i.arg ≥ 1 <<< s then out := (out.push EXTENDED_ARG.toUInt8).push ((i.arg >>> s) &&& 255).toUInt8
    out := (out.push i.op.toUInt8).push (i.arg &&& 255).toUInt8
    for _ in [0:caches i.op] do out := (out.push 0).push 0
  return out

/-- Index in the frame of every cell and free variable: a parameter that is a cell keeps its place. -/
def cellOffsets (m : Meta) : Array Nat := Id.run do
  let n := m.vars.arr.size
  let mut out := #[]
  for h : i in [0:m.cells.arr.size] do out := out.push (m.vars.map[m.cells.arr[i]]?.getD (n + i))
  for i in [0:m.frees.arr.size] do out := out.push (n + m.cells.arr.size + i)
  return out

/-- `prepare_localsplus` -/
def prefix_ (m : Meta) : Flow.FM Unit := do
  let e := (← get).entry
  let fixed := cellOffsets m
  let ncells := m.cells.arr.size
  let mut pre : Array Flow.CI := #[]
  if !m.frees.arr.isEmpty then pre := pre.push { op := COPY_FREE_VARS, arg := m.frees.arr.size }
  let order := (Array.range ncells).qsort fun a b => fixed[a]! < fixed[b]!
  for i in order do pre := pre.push { op := MAKE_CELL, arg := i }
  if m.flags &&& (32 ||| 128 ||| 512) != 0 then
    pre := (pre.push { op := RETURN_GENERATOR, loc := { l := m.first, el := m.first } }).push { op := POP_TOP }
  let p := pre
  Flow.modB e fun b => { b with ins := p ++ b.ins }
  let mut dropped := 0
  let mut map := fixed
  for h : i in [0:fixed.size] do
    if fixed[i] == i + m.vars.arr.size then map := map.set! i (fixed[i] - dropped) else dropped := dropped + 1
  let mp := map
  for i in ← Flow.order do
    Flow.modB i fun b => { b with ins := b.ins.map fun x =>
      if x.op == MAKE_CELL || x.op == LOAD_CLOSURE || x.op == LOAD_DEREF || x.op == STORE_DEREF || x.op == DELETE_DEREF || x.op == LOAD_FROM_DICT_OR_DEREF
      then { x with arg := mp[x.arg]! } else x }

def localsPlus (m : Meta) : Array (String × Nat) := Id.run do
  let mut out := #[]
  for n in m.vars.arr do out := out.push (n, 32 + (if m.hidden.contains n then 16 else 0) + (if m.cells.map.contains n then 64 else 0))
  for n in m.cells.arr do if !m.vars.map.contains n then out := out.push (n, 64)
  for n in m.frees.arr do out := out.push (n, 128)
  return out

end Asm

/-- `optimize_and_assemble_code_unit`, or `_PyCompile_Assemble` when the instructions are kept as they are. -/
def assemble (m : Meta) (is_ : Array Instr) (labels : Array Int) (keep : Bool := false) : Except String Code :=
  let go : Flow.FM Code := do
    Flow.ofInstrs is_ labels
    let consts ← if keep then do Flow.targets; pure m.consts else Flow.optimizeUnit m.consts m.vars.arr.size m.nparams m.first
    Asm.prefix_ m
    let stack ← Flow.stackDepth (m.flags &&& (32 ||| 128 ||| 512) != 0)
    Flow.realOps
    Flow.resolveJumps
    let out ← Flow.toInstrs
    return { name := m.name, qual := m.qual, argc := m.argc, posonly := m.posonly, kwonly := m.kwonly, flags := m.flags, first := m.first, stack, consts
             names := m.names, code := Asm.bytes out, lines := Asm.locations out m.first, excs := Asm.handlers out, locals := Asm.localsPlus m }
  match go.run {} with
  | .ok c _ => .ok c
  | .error e _ => .error e

end LeanPython.VM.Bytecode
