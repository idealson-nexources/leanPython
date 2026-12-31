/- A small part of C, with a meaning: enough for the functions that Lean writes in C for `len` of a list. `docs/native-length.md`.
A pointer is an object and an offset. The memory gives a word for an object and an offset, **or nothing**: a read or a write where there is nothing has no result. So two objects never overlap, and nothing is said of the bytes of a word.
Nothing of the program imports this file. -/
set_option autoImplicit false
namespace LeanPython.VM.Kernel.C

/-- What an expression gives: an integer in 64 bits, extended as its type says (with its sign, or with zeros); a pointer; or nothing, for `void`. -/
inductive V where
  | int (n : BitVec 64)
  | ptr (o : BitVec 64) (off : Nat)
  | void
  deriving DecidableEq
inductive Ty where
  | int (bits : Nat) (signed : Bool)
  | ptr
inductive Op where
  | add | sub | and | or | shl | shr | eq | ne | lt | le

mutual
/-- An expression of C. `gt`: `a > b`, `a` first. `bool`: is it not 0. `block`: `({ …; e; })`. `fetchSub`: `atomic_fetch_sub_explicit`, relaxed, of an `int`: it wraps around, as C says of atomics. Operands and arguments are run from left to right: `tools/native_len.py` refuses C where the order could be seen. `err`: the address of `leanpy_err_`, no object. -/
inductive E where
  | lit (n : BitVec 64)
  | var (i : Nat)
  | err
  | load (t : Ty) (p : E)
  | field (p : E) (off : Nat)
  | elem (p i : E)
  | bin (op : Op) (t : Ty) (a b : E)
  | gt (op : Op) (t : Ty) (a b : E)
  | not (a : E)
  | neg (t : Ty) (a : E)
  | bool (a : E)
  | cast (t : Ty) (a : E)
  | cond (c a b : E)
  | call (f : Nat) (args : Es)
  | block (ss : Ss) (e : E)
  | fetchSub (p x : E)
  | unreachable
inductive Es where
  | nil
  | cons (e : E) (es : Es)
/-- A statement. -/
inductive S where
  | set (i : Nat) (e : E)
  | store (t : Ty) (p e : E)
  | eval (e : E)
  | ret (e : E)
  | leave
  | ite (c : E) (a b : Ss)
  | seq (ss : Ss)
  | goto (l : Nat)
  | label (l : Nat) (ss : Ss)
inductive Ss where
  | nil
  | cons (s : S) (ss : Ss)
end

/-- A function: the numbers of its parameters, and its body. -/
structure Fn where
  params : List Nat
  body : Ss

abbrev Mem := BitVec 64 → Nat → Option V
abbrev Env := Nat → Option V
/-- What a function does: its result and the memory; `none`: C says nothing of it (a read of what is not there, `__builtin_unreachable`). -/
abbrev Calls := Nat → List V → Mem → Option (V × Mem)

def Env.set (r : Env) (i : Nat) (v : V) : Env := fun j => if j = i then some v else r j
/-- A write asks that there is something. -/
def Mem.set (m : Mem) (o : BitVec 64) (off : Nat) (v : V) : Mem := fun p k => if p = o ∧ k = off then some v else m p k

/-- The integer `n` in a type: its low bits, extended again. -/
def wrap (bits : Nat) (signed : Bool) (n : BitVec 64) : BitVec 64 := if signed then (n.setWidth bits).signExtend 64 else (n.setWidth bits).setWidth 64
def V.cast : Ty → V → Option V
  | .int b s, .int n => some (.int (wrap b s n))
  | .int b s, .ptr o k => some (.int (wrap b s (o + BitVec.ofNat 64 k)))
  | .ptr, .int n => some (.ptr n 0)
  | .ptr, .ptr o k => some (.ptr o k)
  | _, .void => none
/-- Is it of the type? -/
def V.fits : Ty → V → Bool
  | .int b s, .int n => wrap b s n == n
  | .ptr, .ptr .. => true
  | _, _ => false
def truth (b : Bool) : V := .int (if b then 1 else 0)
/-- A sum or a difference in a type. **An overflow of signed integers has no result**, as C says nothing of it; for a signed type of 64 bits nothing has one here. -/
def fit (w : Nat) (s : Bool) (n : BitVec 64) : Option V := if s then (if w < 64 ∧ wrap w s n = n then some (.int n) else none) else some (.int (wrap w s n))
/-- An operator, in the type of its result (of its operands for a comparison). `>>` of a signed integer keeps its sign, as clang does (C leaves it to the compiler). -/
def Op.on : Op → Ty → V → V → Option V
  | .eq, _, .ptr a i, .ptr b j => some (truth (a == b && i == j))
  | .ne, _, .ptr a i, .ptr b j => some (truth !(a == b && i == j))
  | .eq, _, .int a, .int b => some (truth (a == b))
  | .ne, _, .int a, .int b => some (truth (a != b))
  | .lt, .int _ s, .int a, .int b => some (truth (if s then a.slt b else a.ult b))
  | .le, .int _ s, .int a, .int b => some (truth (if s then a.sle b else a.ule b))
  | .add, .int w s, .int a, .int b => fit w s (a + b)
  | .sub, .int w s, .int a, .int b => fit w s (a - b)
  | .and, .int w s, .int a, .int b => some (.int (wrap w s (a &&& b)))
  | .or, .int w s, .int a, .int b => some (.int (wrap w s (a ||| b)))
  | .shl, .int w false, .int a, .int b => if b.toNat < w then some (.int (wrap w false (a <<< b.toNat))) else none
  | .shr, .int w s, .int a, .int b => if b.toNat < w then some (.int (if s then a.sshiftRight b.toNat else a >>> b.toNat)) else none
  | _, _, _, _ => none
/-- As a condition. -/
def V.isTrue : V → Option Bool
  | .int n => some (n != 0)
  | .ptr o k => some (o + BitVec.ofNat 64 k != 0)
  | .void => none

inductive Out where
  | next
  | ret (v : V)
  | jump (l : Nat)

mutual
/-- `call` says what the functions do. -/
def E.run (call : Calls) : E → Env → Mem → Option (V × Env × Mem)
  | .lit n, r, m => some (.int n, r, m)
  | .var i, r, m => (r i).bind fun v => some (v, r, m)
  | .err, r, m => some (.ptr 0 0, r, m)
  | .load t p, r, m => (p.run call r m).bind fun
      | (.ptr o k, r, m) => (m o k).bind fun v => if v.fits t then some (v, r, m) else none
      | _ => none
  | .field p off, r, m => (p.run call r m).bind fun
      | (.ptr o k, r, m) => some (.ptr o (k + off), r, m)
      | _ => none
  | .elem p i, r, m => (p.run call r m).bind fun
      | (.ptr o k, r, m) => (i.run call r m).bind fun
        | (.int n, r, m) => some (.ptr o (k + 8 * n.toNat), r, m)
        | _ => none
      | _ => none
  | .bin op t a b, r, m => (a.run call r m).bind fun (x, r, m) => (b.run call r m).bind fun (y, r, m) => (op.on t x y).bind fun v => some (v, r, m)
  | .gt op t a b, r, m => (a.run call r m).bind fun (x, r, m) => (b.run call r m).bind fun (y, r, m) => (op.on t y x).bind fun v => some (v, r, m)
  | .not a, r, m => (a.run call r m).bind fun (x, r, m) => x.isTrue.bind fun b => some (truth !b, r, m)
  | .neg t a, r, m => (a.run call r m).bind fun (x, r, m) => (Op.on .sub t (.int 0) x).bind fun v => some (v, r, m)
  | .bool a, r, m => (a.run call r m).bind fun (x, r, m) => x.isTrue.bind fun b => some (truth b, r, m)
  | .cast t a, r, m => (a.run call r m).bind fun (x, r, m) => (x.cast t).bind fun v => some (v, r, m)
  | .cond c a b, r, m => (c.run call r m).bind fun (x, r, m) => x.isTrue.bind fun q => if q then a.run call r m else b.run call r m
  | .call f args, r, m => (args.run call r m).bind fun (vs, r, m) => (call f vs m).bind fun (v, m) => some (v, r, m)
  | .block ss e, r, m => (ss.run call r m).bind fun
      | (.next, r, m) => e.run call r m
      | _ => none
  | .fetchSub p x, r, m => (p.run call r m).bind fun
      | (.ptr o k, r, m) => (x.run call r m).bind fun (y, r, m) => (m o k).bind fun
        | .int v => match y with
          | .int y => some (.int v, r, m.set o k (.int (wrap 32 true (v - y))))
          | _ => none
        | _ => none
      | _ => none
  | .unreachable, _, _ => none
def Es.run (call : Calls) : Es → Env → Mem → Option (List V × Env × Mem)
  | .nil, r, m => some ([], r, m)
  | .cons e es, r, m => (e.run call r m).bind fun (v, r, m) => (es.run call r m).bind fun (vs, r, m) => some (v :: vs, r, m)
def S.run (call : Calls) : S → Env → Mem → Option (Out × Env × Mem)
  | .set i e, r, m => (e.run call r m).bind fun (v, r, m) => some (.next, r.set i v, m)
  | .store t p e, r, m => (p.run call r m).bind fun
      | (.ptr o k, r, m) => (e.run call r m).bind fun (v, r, m) => (m o k).bind fun _ => (v.cast t).bind fun v => some (.next, r, m.set o k v)
      | _ => none
  | .eval e, r, m => (e.run call r m).bind fun (_, r, m) => some (.next, r, m)
  | .ret e, r, m => (e.run call r m).bind fun (v, r, m) => some (.ret v, r, m)
  | .leave, r, m => some (.ret .void, r, m)
  | .ite c a b, r, m => (c.run call r m).bind fun (x, r, m) => x.isTrue.bind fun q => if q then a.run call r m else b.run call r m
  | .seq ss, r, m => ss.run call r m
  | .goto l, r, m => some (.jump l, r, m)
  | .label _ ss, r, m => ss.run call r m
/-- After a `goto`, what follows is passed until the label: only jumps forward, out of the statements around them. -/
def Ss.run (call : Calls) : Ss → Env → Mem → Option (Out × Env × Mem)
  | .nil, r, m => some (.next, r, m)
  | .cons s ss, r, m => (s.run call r m).bind fun
      | (.next, r, m) => ss.run call r m
      | (.jump l, r, m) => ss.seek call l r m
      | (o, r, m) => some (o, r, m)
def Ss.seek (call : Calls) (l : Nat) : Ss → Env → Mem → Option (Out × Env × Mem)
  | .nil, r, m => some (.jump l, r, m)
  | .cons (.label l' b) ss, r, m => if l = l' then (b.run call r m).bind fun
      | (.next, r, m) => ss.run call r m
      | (.jump l, r, m) => ss.seek call l r m
      | (o, r, m) => some (o, r, m)
    else ss.seek call l r m
  | .cons _ ss, r, m => ss.seek call l r m
end

/-- The parameters, in order. -/
def Env.of : List Nat → List V → Env
  | i :: is, v :: vs => (Env.of is vs).set i v
  | _, _ => fun _ => none
/-- A call: a function without `return` gives nothing. -/
def Fn.run (f : Fn) (call : Calls) (args : List V) (m : Mem) : Option (V × Mem) :=
  if f.params.length = args.length then (f.body.run call (Env.of f.params args) m).bind fun
    | (.next, _, m) => some (.void, m)
    | (.ret v, _, m) => some (v, m)
    | (.jump _, _, _) => none
  else none
/-- The functions of `fs`, that call one another to the depth `d` at most; the others are of `outside`. -/
def calls (fs : Nat → Option Fn) (outside : Calls) : Nat → Calls
  | 0 => fun _ _ _ => none
  | d + 1 => fun f args m => match fs f with
    | some c => c.run (calls fs outside d) args m
    | none => outside f args m
end LeanPython.VM.Kernel.C
