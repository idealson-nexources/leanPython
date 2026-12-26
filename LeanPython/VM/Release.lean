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
initialize heldRefs : Cell (Array Value) ← mkCell #[]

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
/-- What a traceback holds: the innermost frame goes first. -/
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
    variables f
    outer frames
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
  | .dict r => if ← cellAlonePrim r then dict (← (r.ref Dict).take)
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
      let { frame, guard, sub, .. } := s
      drop guard
      if let some v := sub then apart v
      variables frame
  -- finalized first (`runPending`)
  | .obj _ _ (.owned ..) => return
  | .obj c d (.weak p) =>
    if ← cellAlonePrim d then
      if ← ended p then heldRefs.modify (·.push (.obj c d (.weak p)))
  | .obj _ d p =>
    if ← cellAlonePrim d then
      let x ← (d.ref Dict).take
      -- weak references hold what an instance of a subclass of `list`, `dict`… is made of
      if let some g := x.guard then
        for w in (← weakTab.get)[g.key]?.getD #[] do (w.ref WeakData).modify ({ · with prim := .unbound })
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

-- The numbers below: the constructors of `Value`, and the fields of `Dict`, `ExcData`, `TbData`, `Frame` and `GenState` that are read in place.
example (a : Array Value) : (Value.tuple a).ctorIdx = 11 := rfl
example (r : U) : (Value.list r).ctorIdx = 12 ∧ (Value.dict r).ctorIdx = 13 ∧ (Value.cell r).ctorIdx = 25 := ⟨rfl, rfl, rfl⟩
example (v : Value) (r : U) : (Value.obj v r v).ctorIdx = 21 ∧ (Value.meth v v none).ctorIdx = 24 ∧ (Value.gen 0 r).ctorIdx = 27 := ⟨rfl, rfl, rfl⟩
example (r : U) : (Value.exc r).ctorIdx = 32 ∧ (Value.weak r).ctorIdx = 33 ∧ (Value.opq r).ctorIdx = 35 := ⟨rfl, rfl, rfl⟩
example (g : Guard) (v : Value) : (Value.owned g v).ctorIdx = 36 := rfl
/- Would something end with this value whose place in the order shows: an object with a finalizer, a weak reference with a callback? Reads only what nothing else
holds, from array to array (`st_`, and the place in each, `ix_`). Where it cannot tell, the answer is yes: more than 32 arrays one in the other, a bound method whose object goes with it, a generator that waits for another one.
What stands twice in the same value is not seen: it is left to Lean. -/
@[extern c inline "({ lean_object *st_[64], *x_ = (lean_object*)#1; size_t ix_[64]; unsigned n_ = 0; uint8_t r_ = 0; \
  if (!lean_is_scalar(x_) && lean_ptr_tag(x_) == 11) { lean_object* a_ = lean_ctor_get(x_, 0); size_t z_ = a_->m_rc == 1 ? lean_array_size(a_) : 0, i_ = 0; lean_object** q_ = lean_array_cptr(a_); \
    while (i_ < z_ && (lean_is_scalar(q_[i_]) || q_[i_]->m_rc != 1 || lean_ptr_tag(q_[i_]) < 11)) i_++; if (i_ == z_) x_ = lean_box(0); } \
  for (;;) { while (!lean_is_scalar(x_) && x_->m_rc == 1) { lean_object *d_ = 0, *e_ = 0, *f_ = 0; unsigned t_ = lean_ptr_tag(x_); if (n_ > 32) { r_ = 1; break; } \
      if (t_ == 11) { ix_[n_] = 0; st_[n_++] = lean_ctor_get(x_, 0); } \
      else if (t_ == 12) { ix_[n_] = 0; st_[n_++] = (lean_ctor_get(x_, 0)->m_rc == 1 ? ((lean_ref_object*)lean_ctor_get(x_, 0))->m_value : 0); } \
      else if (t_ == 13) d_ = (lean_ctor_get(x_, 0)->m_rc == 1 ? ((lean_ref_object*)lean_ctor_get(x_, 0))->m_value : 0); \
      else if (t_ == 25) { x_ = (lean_ctor_get(x_, 0)->m_rc == 1 ? ((lean_ref_object*)lean_ctor_get(x_, 0))->m_value : 0); if (x_) continue; x_ = lean_box(0); } \
      else if (t_ == 24) { if ((!lean_is_scalar(lean_ctor_get(x_, 0)) && lean_ctor_get(x_, 0)->m_rc == 1) || (!lean_is_scalar(lean_ctor_get(x_, 1)) && lean_ctor_get(x_, 1)->m_rc == 1) || !lean_is_scalar(lean_ctor_get(x_, 2))) r_ = 1; } \
      else if (t_ == 27) { lean_object* g_ = (lean_ctor_get(x_, 1)->m_rc == 1 ? ((lean_ref_object*)lean_ctor_get(x_, 1))->m_value : 0); if (g_ && !lean_is_scalar(g_)) { if (!lean_is_scalar(lean_ctor_get(g_, 5))) r_ = 1; f_ = lean_ctor_get(g_, 0); } } \
      else if (t_ == 21) { lean_object* p_ = lean_ctor_get(x_, 2); d_ = (lean_ctor_get(x_, 1)->m_rc == 1 ? ((lean_ref_object*)lean_ctor_get(x_, 1))->m_value : 0); \
        if (!lean_is_scalar(p_)) { unsigned k_ = lean_ptr_tag(p_); if (k_ == 36) r_ = 1; \
          else if (k_ == 33) { if (d_ && !lean_is_scalar(d_) && lean_array_size(lean_ctor_get(d_, 3))) r_ = 1; } \
          else if (k_ == 32) e_ = (lean_ctor_get(p_, 0)->m_rc == 1 ? ((lean_ref_object*)lean_ctor_get(p_, 0))->m_value : 0); \
          else if (k_ == 11) { ix_[n_] = 0; st_[n_++] = lean_ctor_get(p_, 0); } \
          else if ((k_ == 12 || k_ == 13) && lean_ctor_get(p_, 0)->m_rc != 1) r_ = 1; \
          else if (k_ == 12) { ix_[n_] = 0; st_[n_++] = (lean_ctor_get(p_, 0)->m_rc == 1 ? ((lean_ref_object*)lean_ctor_get(p_, 0))->m_value : 0); } \
          else if (k_ == 13) { lean_object* q_ = (lean_ctor_get(p_, 0)->m_rc == 1 ? ((lean_ref_object*)lean_ctor_get(p_, 0))->m_value : 0); if (q_ && !lean_is_scalar(q_)) { ix_[n_] = ix_[n_ + 1] = 0; st_[n_++] = lean_ctor_get(q_, 0); st_[n_++] = lean_ctor_get(q_, 6); } } } } \
      if (r_) break; \
      if (d_ && !lean_is_scalar(d_)) { ix_[n_] = ix_[n_ + 1] = ix_[n_ + 2] = 0; st_[n_++] = lean_ctor_get(d_, 0); st_[n_++] = lean_ctor_get(d_, 3); st_[n_++] = lean_ctor_get(d_, 6); } \
      if (e_ && !lean_is_scalar(e_)) { lean_object* b_ = lean_ctor_get(e_, 3); if (!lean_is_scalar(lean_ctor_get(e_, 1)) || !lean_is_scalar(lean_ctor_get(e_, 2))) { r_ = 1; break; } \
        ix_[n_] = ix_[n_ + 1] = 0; st_[n_++] = lean_ctor_get(e_, 0); st_[n_++] = lean_ctor_get(lean_ctor_get(e_, 4), 0); \
        while (!lean_is_scalar(b_) && b_->m_rc == 1 && lean_ptr_tag(b_) == 21 && !lean_is_scalar(lean_ctor_get(b_, 2)) && lean_ptr_tag(lean_ctor_get(b_, 2)) == 35) { \
          lean_object* u_ = ((lean_ref_object*)lean_ctor_get(lean_ctor_get(b_, 2), 0))->m_value; if (!u_ || lean_is_scalar(u_)) break; if (n_ > 56) { r_ = 1; break; } \
          lean_object* l_ = lean_ctor_get(lean_ctor_get(u_, 0), 0); if (l_->m_rc == 1) { ix_[n_] = 0; st_[n_++] = ((lean_ref_object*)l_)->m_value; } b_ = lean_ctor_get(u_, 2); } } \
      if (f_ && f_->m_rc == 1 && lean_ctor_get(f_, 0)->m_rc == 1) { ix_[n_] = 0; st_[n_++] = ((lean_ref_object*)lean_ctor_get(f_, 0))->m_value; } \
      break; } \
    if (r_) break; \
    x_ = 0; while (n_ && !x_) { lean_object* a_ = st_[n_ - 1]; if (!a_ || lean_is_scalar(a_) || a_->m_rc != 1) { n_--; continue; } \
      size_t z_ = lean_array_size(a_), i_ = ix_[n_ - 1]; lean_object** q_ = lean_array_cptr(a_); \
      while (i_ < z_ && (lean_is_scalar(q_[i_]) || q_[i_]->m_rc != 1 || !((0xB203800u >> (lean_ptr_tag(q_[i_]) & 31)) & 1) || lean_ptr_tag(q_[i_]) > 31)) i_++; \
      if (i_ < z_) { x_ = q_[i_]; ix_[n_ - 1] = i_ + 1; } else n_--; } \
    if (!x_) break; } r_; })"]
private opaque hidesPrim (v : @& Value) : BaseIO Bool

/-- `v` goes. Called for tuples, lists, dicts, instances, bound methods, cells and generators that nothing else holds. -/
@[export lp_let_go] def endOf (v : Value) : BaseIO Unit := do if ← hidesPrim v then apart v

end LeanPython.VM
