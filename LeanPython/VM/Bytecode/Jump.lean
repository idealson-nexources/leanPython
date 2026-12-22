/- Where a trace function may send a frame that runs bytecode (after Objects/frameobject.c).
The stack is modelled by a number, three bits for each value, the last pushed in the lowest ones. -/
import LeanPython.VM.Bytecode.Op
set_option autoImplicit false

namespace LeanPython.VM.Bytecode.Jump

def iterator : Int := 1
def except : Int := 2
def object : Int := 3
def null : Int := 4
def lasti : Int := 5
def unknown : Int := -2
def overflowed : Int := -1

def push (s k : Int) : Int := if s < 0 || s ≥ 2 ^ 60 then overflowed else s * 8 + k
def pop (s : Int) : Int := s.fdiv 8
def top (s : Int) : Int := s.fmod 8
def peek (s : Int) (n : Nat) : Int := top (s.fdiv (8 ^ (n - 1)))
def swap (s : Int) (n : Nat) : Int :=
  if s < 0 then s else
  let a := peek s n
  let b := top s
  s + (b - a) * 8 ^ (n - 1) + (a - b)
partial def popTo (s : Int) (level : Nat) : Int :=
  if level == 0 then 0 else if s > 7 * 8 ^ (level - 1) then popTo (pop s) level else s

/-- `mark_stacks`: the stack before each unit. `excs`: start, target, depth and whether the place of the error is pushed. -/
partial def stacks (ops : ByteArray) (args : Array Nat) (gen : Bool) (excs : Array (Nat × Nat × Nat × Bool)) : Array Int := Id.run do
  let len := args.size
  let mut st := Array.replicate (len + 1) unknown
  st := st.set! 0 (if gen then object else 0)
  let mut todo := true
  while todo do
    todo := false
    let mut i := 0
    while i < len do
      let mut s := st[i]!
      while i < len && (ops.get! i).toNat == Op.EXTENDED_ARG do
        i := i + 1
        st := st.set! i s
      if i ≥ len then break
      let op := (ops.get! i).toNat
      let arg := args[i]!
      let nx := i + caches op + 1
      if s != unknown then
        if [Op.POP_JUMP_IF_FALSE, Op.POP_JUMP_IF_TRUE, Op.POP_JUMP_IF_NONE, Op.POP_JUMP_IF_NOT_NONE].contains op then
          s := pop s
          st := (st.setIfInBounds (nx + arg) s).setIfInBounds nx s
        else if op == Op.SEND then st := (st.setIfInBounds (nx + arg) s).setIfInBounds nx s
        else if op == Op.JUMP_FORWARD then st := st.setIfInBounds (nx + arg) s
        else if op == Op.JUMP_BACKWARD || op == Op.JUMP_BACKWARD_NO_INTERRUPT then
          let j := nx - arg
          if st[j]! == unknown && j < i then todo := true
          st := st.set! j s
        else if op == Op.FOR_ITER then
          s := push s object
          st := (st.setIfInBounds nx s).setIfInBounds (nx + arg) s
        else if [Op.RETURN_VALUE, Op.RETURN_CONST, Op.RAISE_VARARGS, Op.RERAISE].contains op then pure ()
        else
          let two := arg % 2 == 1
          s :=
            if op == Op.GET_ITER || op == Op.GET_AITER then push (pop s) iterator
            else if op == Op.END_ASYNC_FOR then pop (pop s)
            else if op == Op.PUSH_EXC_INFO then push s except
            else if op == Op.POP_EXCEPT then pop s
            else if op == Op.PUSH_NULL then push s null
            else if op == Op.LOAD_GLOBAL then push (if two then push s null else s) object
            else if op == Op.LOAD_ATTR then if two then push (push (pop s) null) object else s
            else if op == Op.CALL then push ((List.range (arg + 2)).foldl (fun s _ => pop s) s) object
            else if op == Op.SWAP then swap s arg
            else if op == Op.COPY then push s (peek s arg)
            else match popPush op arg with
              | none => overflowed
              | some (a, b) =>
                if b ≥ a then (List.range (b - a).toNat).foldl (fun s _ => push s object) s
                else (List.range (a - b).toNat).foldl (fun s _ => pop s) s
          st := st.setIfInBounds nx s
      i := nx
    for (start, target, depth, last) in excs do
      if st[start]! != unknown && st[target]! == unknown then
        todo := true
        let s := popTo st[start]! depth
        st := st.set! target (push (if last then push s lasti else s) except)
  return st

def fits (a b : Int) : Bool :=
  if b == 0 then false else if b == object then a != null else if b == null then true else a == b
partial def compatible (a b : Int) : Bool :=
  if a < 0 || b < 0 then false else
  let rec cut (a : Int) : Int := if a > b then cut (pop a) else a
  let rec go (a b : Int) : Bool := if a == 0 then b == 0 else fits (top a) (top b) && go (pop a) (pop b)
  go (cut a) b

def explain (s : Int) : String :=
  if s == overflowed then "stack is too deep to analyze"
  else if s == unknown then "can't jump into an exception handler, or code may be unreachable"
  else if top s == except then "can't jump into an 'except' block as there's no exception"
  else if top s == lasti then "can't jump into a re-raising block as there's no location"
  else if top s == iterator then "can't jump into the body of a for loop"
  else "incompatible stacks"

/-- From unit `i` to one of `places`: the unit with the highest stack, or why not. -/
def choose (st : Array Int) (i : Nat) (places : List Nat) : Except String Nat := Id.run do
  let start := st[i]!
  let mut best := overflowed
  let mut addr := none
  let mut told := false
  let mut msg := "cannot find bytecode for specified line"
  for k in places do
    let s := st[k]!
    if compatible start s then
      if s > best then
        best := s
        addr := some k
    else if addr.isNone && !told then
      if start == overflowed then msg := "stack to deep to analyze"
      else if start == unknown then msg := "can't jump from unreachable code"
      else
        msg := explain s
        told := true
  return match addr with | some k => .ok k | none => .error msg

end LeanPython.VM.Bytecode.Jump
