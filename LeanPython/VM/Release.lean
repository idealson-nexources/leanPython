/- The end of a value that a program lets go, in the order of CPython.

Lean frees what an array holds from the last element to the first, for lists as for dicts. That is the order of CPython for lists and tuples, not for the values of a
dict, the attributes of an instance and the variables of a frame. Where a program lets a value go (the end of a function, a name that is deleted or gets another value,
the end of a handler, an object that was finalized), `endOf` takes it apart. No Python code runs meanwhile: what ends is noted in `deadObjs` and `deadKeys` in the
right order, and `runPending` does the rest.

Nothing of this is seen, and nothing is done, before the program has an instance with `__del__` or a weak reference with a callback (`orderly`, `Value.lean`). -/
import LeanPython.VM.Code
import Std.Data.HashMap

set_option autoImplicit false

namespace LeanPython.VM

/-- Values that `endOf` is taking apart, one within the other. -/
initialize releasing : Cell Nat ← mkCell 0
/-- Weak references by guard key. -/
initialize weakTab : Cell (Std.HashMap USize (Array U)) ← mkCell {}
/-- Weak references with a callback whose container went after an object had ended: they live until the callbacks are called, as they do in CPython if the object
stands before them in the order of its end. -/
initialize heldRefs : Late (Array Value) ← mkLate #[]
/-- The types `frame` and `traceback` by address, which `Obj.lean` makes. -/
initialize frameClass : Cell USize ← mkCell 0
initialize tracebackClass : Cell USize ← mkCell 0

@[extern c inline "((uint8_t)(!lean_is_scalar(#2) && lean_is_exclusive(#2)))"] private opaque arrAlonePrim {α : Type} (a : @& Array α) : BaseIO Bool
@[extern c inline "((uint8_t)lean_is_exclusive(#1))"] private opaque cellAlonePrim (u : @& U) : BaseIO Bool

/-- Let go now, not when the compiler sees that nothing uses it any more. -/
@[extern c inline "({ lean_dec(#2); lean_box(0); })"] private opaque dropPrim {α : Type} (a : α) : BaseIO Unit
@[noinline] def dropRefs (a : Array Value) : BaseIO Unit := dropPrim a
@[noinline] private def drop (g : Option Guard) : BaseIO Unit := dropPrim g

/-- May the end of this value be the end of others that matter? -/
private def parts (v : @& Value) : Bool :=
  match v with
  | .tuple _ | .list _ | .dict _ | .obj .. | .meth .. | .cell _ | .gen .. => true
  | _ => false

/-- Has the object of this reference just ended, or does it wait for its finalizer? -/
@[noinline] private def ended (p : U) : BaseIO Bool := do
  if !(← anyEnded) then return false
  let w ← (p.ref WeakData).get
  if ← hasEnded w.key then return true
  (← waitingObjs w.key).anyM fun o => return match ← (o.ref Value).get with | .obj _ a _ => a.raw == w.addr | _ => false

mutual
/-- Let the elements before `n` go, from the last to the first. -/
private partial def lastFirst (a : Array Value) : BaseIO Unit := do
  if !(a.any (parts ·)) then return
  if !(← arrAlonePrim a) then return
  down a
private partial def down (a : Array Value) : BaseIO Unit := do
  if h : 0 < a.size then
    let v := a[a.size - 1]
    let a := a.pop
    apart v
    down a
/-- Let the elements go from the `i`th on. -/
private partial def firstLast (a : Array Value) : BaseIO Unit := do
  if !(a.any (parts ·)) then return
  if !(← arrAlonePrim a) then return
  up a 0
private partial def up (a : Array Value) (i : Nat) : BaseIO Unit := do
  if h : i < a.size then
    let v := a[i]
    let a := a.set i .unbound
    apart v
    up a (i + 1)
/-- Each key, then its value. -/
private partial def pairs (ks vals : Array Value) (i : Nat) : BaseIO Unit := do
  if h : i < vals.size ∧ i < ks.size then
    let k := ks[i]
    let v := vals[i]
    let ks := ks.set i .unbound
    let vals := vals.set i .unbound
    apart k
    apart v
    pairs ks vals (i + 1)
private partial def dict (d : Dict) : BaseIO Unit := do
  let ⟨vals, _, _, slots, fwd, guard, ks⟩ := d
  if fwd.isSome then return
  drop guard
  firstLast slots
  if ks.any (parts ·) then
    if (← arrAlonePrim ks) && (← arrAlonePrim vals) then return ← pairs ks vals 0
  firstLast vals
/-- What a traceback holds: the innermost frame goes first. Each has a frame object in CPython (`frame_dealloc`). -/
private partial def trace (v : Value) (frames : Array Frame) : BaseIO Unit := do
  if let .obj _ _ (.opq u) := v then
    if ← cellAlonePrim u then
      let d ← (u.ref TbData).take
      let ⟨frame, _, next, _⟩ := d
      return ← trace next (frames.push frame)
  outer frames
private partial def outer (frames : Array Frame) : BaseIO Unit := do
  if h : 0 < frames.size then
    let f := frames[frames.size - 1]
    let frames := frames.pop
    kept f
    outer frames
/-- The frame of a frame object. Its namespace goes before its variables: that of a class body, or the dict that `f_locals` gave. At the end of a call it goes after them. -/
private partial def kept (f : Frame) : BaseIO Unit := do
  if !(← cellAlonePrim f.locals.ref) then return
  let ⟨locals, globals, ns, code, back, callPos, nsObj, builtins, gen⟩ := f
  if let some u := ns then apart (.dict u)
  apart nsObj
  let i := code.info.slotNames.size
  if let .dict u := (← locals.get)[i]?.getD .unbound then
    if let some d := (← (u.ref Dict).get).getStr? "f_locals" then
      (u.ref Dict).modify (·.setStr "f_locals" .none)
      apart d
  variables ⟨locals, globals, none, code, none, callPos, .unbound, builtins, gen⟩
  if let some f := back then kept f
private partial def variables (f : Frame) : BaseIO Unit := do
  if let .more f ← dropFrame f then variables f
private partial def apart (v : Value) : BaseIO Unit := do
  if !parts v then return
  let n ← releasing.get
  -- further down it is left to Lean, which needs no stack
  if n ≥ 100 then return
  releasing.set (n + 1)
  within v
  releasing.set n
private partial def within (v : Value) : BaseIO Unit := do
  match v with
  | .tuple a => lastFirst a
  | .list r => if ← cellAlonePrim r then lastFirst (← (r.ref (Array Value)).take)
  | .dict r => if ← cellAlonePrim r then dict (← (r.ref Dict).last)
  | .cell r => if ← cellAlonePrim r then apart (← (r.ref Value).take)
  | .meth self f guard => do
    drop guard
    apart f
    apart self
  | .gen _ r =>
    if ← cellAlonePrim r then
      let s ← (r.ref GenState).take
      -- its end is that of the copy that the owner has
      if s.owner.isSome then return
      let { frame, guard, sub, exc, stack, .. } := s
      drop guard
      -- `GeneratorExit` leaves the handler where it stopped before the function ends
      apart exc
      if let some v := sub then apart v
      -- the iterators of the loops it is in, the innermost first
      for k in stack do if let .for_ _ _ it .. := k then apart it
      variables frame
  -- finalized first (`runPending`)
  | .obj _ _ (.owned ..) => return
  | .obj c d (.weak p) =>
    if ← cellAlonePrim d then
      if ← ended p then heldRefs.modify (·.push (.obj c d (.weak p)))
  | .obj (.cls c) _ (.opq u) => do
    if c.raw == (← tracebackClass.get) then trace v #[]
    else if c.raw == (← frameClass.get) then
      if ← cellAlonePrim u then kept (← (u.ref Frame).take)
  | .obj _ d p =>
    if ← cellAlonePrim d then
      let x ← (d.ref Dict).last
      -- weak references hold what an instance of a subclass of `list`, `dict`… is made of
      if let some g := x.guard then
        for w in (← weakTab.get)[← g.key]?.getD #[] do (w.ref WeakData).modify ({ · with prim := .unbound })
      dict x
      match p with
      | .exc e =>
        if ← cellAlonePrim e then
          let x ← (e.ref ExcData).take
          let ⟨args, cause, context, _, tb, fields⟩ := x
          dict fields
          lastFirst args
          trace tb #[]
          apart cause
          apart context
      | p => apart p
  | _ => return
end

@[extern c inline "((uint8_t)(!lean_is_scalar(#1) && lean_is_exclusive(#1)))"] private opaque alonePrim (v : @& Value) : BaseIO Bool

/- Would something end with this value whose place in the order shows: an object with a finalizer, a weak reference with a callback? Reads only what nothing else
holds. Where it does not look, the answer is yes: 32 values one in the other, a bound method whose object goes with it, a generator that waits for another one, an
exception with a cause or a context. What stands twice in the same value is not seen: it is left to Lean. A wrong answer changes the order in which finalizers run, nothing else.
Only what the arguments, which are lent, hold is asked if it is alone: a field that was read out of a cell has one reference more while it is read. -/
mutual
private partial def hidesIn (a : @& Array Value) (n : USize) : BaseIO Bool := do
  if ← arrAlonePrim a then hidesAny a n else return false
/-- The same for what was read out of a cell: that, or the reading, holds the array too. -/
private partial def hidesAny (a : @& Array Value) (n : USize) : BaseIO Bool :=
  a.anyM fun v => do if parts v then if ← alonePrim v then hides v n else return false else return false
private partial def hidesInDict (r : @& U) (n : USize) : BaseIO Bool := do
  if !(← cellAlonePrim r) then return false
  let d ← (r.ref Dict).get
  if ← hidesAny d.vals n then return true
  if d.slots.size > 0 then if ← hidesAny d.slots n then return true
  hidesAny d.ks n
/-- The attributes of an instance: a weak reference with a callback may look at it. The guard is also there for other references, and for C code that watches the dict. -/
private partial def hidesInObj (d : @& U) (n : USize) : BaseIO Bool := do
  if !(← cellAlonePrim d) then return false
  if let some g := (← (d.ref Dict).get).guard then if (← watched.get).contains (← g.key) then return true
  hidesInDict d n
private partial def hidesInFrames (tb : @& Value) (n : USize) : BaseIO Bool := do
  let .obj _ _ (.opq u) := tb | return false
  let d ← (u.ref TbData).get
  if ← hidesInFrame d.frame n then return true
  hidesInFrames d.next n
/-- A frame whose `f_locals` was read holds its values twice: yes. -/
private partial def hidesInFrame (f : @& Frame) (n : USize) : BaseIO Bool := do
  let a ← f.locals.get
  if let .dict u := a[f.code.info.slotNames.size]?.getD .unbound then
    if ((← (u.ref Dict).get).getStr? "f_locals").isSome then return true
  if let some u := f.ns then if ← hidesInDict u n then return true
  if ← hidesAny #[f.nsObj] n then return true
  if ← hidesAny a n then return true
  -- the frame that called it, if it has ended too
  let some b := f.back | return false
  if n == 0 then return true
  if ← cellAlonePrim b.locals.ref then hidesInFrame b (n - 1) else return false
private partial def hides (v : @& Value) (n : USize) : BaseIO Bool := do
  if n == 0 then return true
  let n := n - 1
  match v with
  | .tuple a => hidesIn a n
  | .list r => if ← cellAlonePrim r then hidesAny (← (r.ref (Array Value)).get) n else return false
  | .dict r => hidesInDict r n
  -- what a closure's variable holds may be big, and held elsewhere
  | .cell r => if ← cellAlonePrim r then return parts (← (r.ref Value).get) else return false
  | .meth self f guard => return guard.isSome || (← alonePrim self) || (← alonePrim f)
  | .gen _ r =>
    if !(← cellAlonePrim r) then return false
    let s ← (r.ref GenState).get
    if s.sub.isSome || !(s.exc matches .none) then return true
    hidesInFrame s.frame n
  | .obj c d p =>
    match p with
    | .unbound => hidesInObj d n
    | .opq u =>
      let .cls c := c | hidesInObj d n
      if c.raw == (← tracebackClass.get) then hidesInFrames v n
      else if c.raw == (← frameClass.get) then if ← cellAlonePrim u then hidesInFrame (← (u.ref Frame).get) n else return false
      else hidesInObj d n
    | .owned .. => return true
    | .weak _ => if ← cellAlonePrim d then return (← (d.ref Dict).get).slots.size > 0 else return false
    | .exc e =>
      if ← cellAlonePrim e then
        let x ← (e.ref ExcData).get
        if !(x.cause matches .none) || !(x.context matches .none) then return true
        if ← hidesAny x.args n then return true
        if ← hidesAny x.fields.vals n then return true
        if ← hidesInFrames x.tb n then return true
      hidesInObj d n
    -- weak references hold it too
    | .list r | .dict r => if ← cellAlonePrim r then if ← hidesInObj d n then return true else hides p n else return true
    | .tuple a => if ← hidesInObj d n then return true else hidesIn a n
    | _ => hidesInObj d n
  | _ => return false
end

/-- `v` goes. Does something for tuples, lists, dicts, instances, bound methods, cells and generators that nothing else holds. That is asked first: `letEnd` comes here
with values that others hold too, which do not end, and to look into one of them would take as long as it is big, each time. -/
@[export lp_let_go] def endOf (v : Value) : BaseIO Unit := do if ← alonePrim v then if ← hides v 32 then apart v

/-- The variables that `frame.clear()` takes, from the first to the last. -/
def endAll (a : Array Value) : BaseIO Unit := do
  let mut a := a
  for i in [0:a.size] do
    let v := a[i]!
    a := a.set! i .unbound
    endOf v

end LeanPython.VM
