/- `itertools`. -/
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM

/-- State of an iterator defined with `Iter.fn`. -/
def itState (v : Value) : M (Cell (Array Value)) := do
  match v.prim with
  | .iter _ r => match ← (r.ref Iter).get with | .fn _ s | .via _ s => return s | _ => typeError "bad iterator"
  | _ => typeError "bad iterator"

initialize teeDataT : Value ← mkCls "itertools" "_tee_dataobject" (final := true)

/-- `PyLong_AsSsize_t`: an integer itself, not something with `__index__`. -/
def stateInt (v : Value) : M Int := do
  match v.prim with
  | .int _ | .bool _ => ssize v
  | _ => typeError "an integer is required"

/-- Next item of `chain`, whose state is the current iterator and the source of iterables. `tried`: `iterStep` was, and gave nothing (`Iter.via`). -/
partial def chainNext (st : Cell (Array Value)) (tried : Bool := true) : M (Option Value) := do
  let s ← st.get
  if s.size < 2 then return none
  match s[0]! with
  | .unbound =>
    let src := s[1]!
    match ← (try next? src catch e => st.set #[]; throw e) with
    | none => st.set #[]; return none
    | some x =>
      let it ← try getIter x catch e => st.set #[]; throw e
      st.set #[it, src]
      chainNext st false
  | it =>
    let r ← if tried then (try innerNext? it catch e => ended none e) else next? it
    if r.isSome then return r
    st.modify fun s => if s.isEmpty then s else s.set! 0 .unbound
    chainNext st false

/-- The item `n` of a product, made from the one before: only the digits up to the first that is not 0 are new. `i` digits are left. -/
partial def prodNext (pools : @& Array Value) (last : Array Value) (n i : Nat) : Option (Array Value) :=
  if i == 0 then none else
  match pools[i - 1]! with
  | .tuple pool =>
    let d := n % pool.size
    let last := last.set! (i - 1) pool[d]!
    if d != 0 then some last else prodNext pools last (n / pool.size) (i - 1)
  | _ => none

-- `combinations` and `permutations` change their indices and their last tuple in place, from the first index that moves on.
private def natOf (v : Value) : Nat := match v with | .int n => n.toNat | _ => 0
private def tupOf (v : Value) : Array Value := match v with | .tuple a => a | _ => #[]
/-- What an iterator holds, taken out of it: nothing else has it then. -/
@[noinline] private def takeAll (c : Cell (Array Value)) : BaseIO (Array Value) := c.modifyGet fun a => (a, #[])
/-- The array of a tuple at a place, which is `none` after `clear`. -/
@[noinline] private def innerAt (s : @& Array Value) (i : Nat) : BaseIO (Array Value) := return tupOf s[i]!
@[noinline] private def clear (s : Array Value) (i : Nat) : BaseIO (Array Value) := return s.set! i .none

/-- One more than the last place below `i` whose index can still grow, 0 if there is none. `step` is 0 with replacement, else 1. -/
private partial def comboTurn (ix : @& Array Value) (n step i : Nat) : Nat :=
  if i == 0 then 0 else
  if natOf ix[i - 1]! == n - 1 - step * (ix.size - i) then comboTurn ix n step (i - 1) else i
/-- Indices `v`, `v + step`… from the place `i` on. -/
private partial def comboFill (step i v : Nat) (ix : Array Value) : Array Value :=
  if i ≥ ix.size then ix else comboFill step (i + 1) (v + step) (ix.set! i (.int v))
/-- The items of the indices from the place `i` on, of all if `out` is a new array: its items are then `unbound`. -/
private partial def itemsAt (pool ix : @& Array Value) (i : Nat) (out : Array Value) : Array Value :=
  if i != 0 && (out[0]! matches .unbound) then itemsAt pool ix 0 out else
  if i ≥ out.size then out else itemsAt pool ix (i + 1) (out.set! i pool[natOf ix[i]!]!)
/-- Give the tuple that comes next, made in the last one, `last`, if the program did not keep it. -/
@[inline] private def giveNext (last : Cell (Array Value)) (pool ix : Array Value) (i r : Nat) : BaseIO (Option Value) := do
  let old ← takeAll last
  let out := itemsAt pool ix i (if old.size == r then old else Array.replicate r .unbound)
  last.set out
  return some (.tuple out)

/-- The state of `combinations` is its pool, its length, its indices, whether it begins (`none` after `setstate`: the last tuple is of no use); the two first ones at the end, a third with them if it never had an item. -/
private def comboNext (step : Nat) (st last : Cell (Array Value)) : BaseIO (Option Value) := do
  let s ← takeAll st
  if s.size < 4 then st.set s; return none
  let pool ← innerAt s 0
  let r := natOf s[1]!
  let ix ← innerAt s 2
  if s[3]! matches .bool true then
    st.set (s.set! 3 (.bool false))
    return ← giveNext last pool ix 0 r
  let i := comboTurn ix pool.size step r
  if i == 0 then st.set #[s[0]!, s[1]!]; return none
  let s ← clear s 2
  let v := natOf ix[i - 1]! + 1
  let ix := comboFill step (i - 1) v ix
  let from_ := if s[3]! matches .none then 0 else i - 1
  st.set ((s.set! 2 (.tuple ix)).set! 3 (.bool false))
  giveNext last pool ix from_ r

/-- The items from `i` to the end of `a`, moved by one, the first one last. -/
private partial def turnLeft (a : Array Value) (i : Nat) (x : Value) : Array Value :=
  if i + 1 < a.size then let y := a[i + 1]!; turnLeft (a.set! i y) (i + 1) x else a.set! i x
/-- The step of `permutations` before the place `i`: the place that changes, the indices, the cycles. -/
private partial def permTurn (n i : Nat) (ix cy : Array Value) : Option (Nat × Array Value × Array Value) :=
  if i == 0 then none else
  let i := i - 1
  let k := natOf cy[i]! - 1
  if k == 0 then
    let x := ix[i]!
    permTurn n i (turnLeft ix i x) (cy.set! i (.int ((n - i : Nat) : Int))) else
  let (x, y) := (ix[i]!, ix[n - k]!)
  some (i, (ix.set! i y).set! (n - k) x, cy.set! i (.int k))
/-- The state of `permutations` is its pool, its length, its indices, its cycles, whether it begins, as above; the two first ones at the end, a third with them if it never had an item. -/
private def permNext (st last : Cell (Array Value)) : BaseIO (Option Value) := do
  let s ← takeAll st
  if s.size < 5 then st.set s; return none
  let pool ← innerAt s 0
  let r := natOf s[1]!
  let ix ← innerAt s 2
  if s[4]! matches .bool true then
    st.set (s.set! 4 (.bool false))
    return ← giveNext last pool ix 0 r
  let cy ← innerAt s 3
  let s ← clear (← clear s 2) 3
  match permTurn pool.size r ix cy with
  | none => st.set (s.extract 0 2); return none
  | some (i, ix, cy) =>
    let from_ := if s[4]! matches .none then 0 else i
    st.set (((s.set! 2 (.tuple ix)).set! 3 (.tuple cy)).set! 4 (.bool false))
    giveNext last pool ix from_ r

/-- `iterNext?` for an iterator that lets go of its source, whatever the exception: `over` does it. -/
@[inline] private def nextOr (it : Value) (over : M Unit) : M (Option Value) := do
  try iterNext? it catch e => over; throw e

def initItertools : BaseIO Unit := do
  let mk (cls : Value) (kind : String) (state : Array Value) (step : Cell (Array Value) → M (Option Value)) : M Value := do
    let st ← mkCell state
    wrapAs cls (iterT kind) (← mkIter kind (if kind == "chain" then .via (step st) st else .fn (step st) st))
  -- subclasses with their own `__init__` may take keyword arguments
  let ownInit (c : Value) : M Bool := return (← lookupMro c "__init__").any (· matches .func _)
  let big {α : Type} (v : Value) (m : String) : M α := do let _ := v; valueError m
  let arr (v : Value) : Array Value := match v with | .tuple a => a | _ => #[]
  let ints (a : Array Nat) : Value := .tuple (a.map fun (n : Nat) => .int n)
  let nat (v : Value) : Nat := match v with | .int n => n.toNat | _ => 0
  -- copying through pickle is deprecated
  let reduce (kind : String) (f : Value → Array Value → M Value) := regS (iterT kind) "__reduce__" "" fun v _ => do
    issue "DeprecationWarning" "Pickle, copy, and deepcopy support will be removed from itertools in Python 3.14."
    f v (← (← itState v).get)
  let setstate (kind : String) (f : Cell (Array Value) → Value → M Unit) := regS (iterT kind) "__setstate__" "state, /" fun v a => do
    issue "DeprecationWarning" "Pickle, copy, and deepcopy support will be removed from itertools in Python 3.14."
    f (← itState v) a[0]!; return .none
  let new (kind sig : String) (f : Value → Array Value → M Value) := regNew (iterT kind) sig f

  -- total (unbound before the first item), iterator, function
  new "accumulate" "iterable, func=, *, initial=" fun c a => do
    let it ← getIter a[0]!
    let init := dUnb a[2]! .none
    mk c "accumulate" #[.unbound, it, dUnb a[1]! .none, init] fun st => do
      let s ← st.get
      if !(s[3]! matches .none) then
        st.set ((s.set! 0 s[3]!).set! 3 .none)
        return some s[3]!
      let some x ← iterNext? s[1]! | return none
      -- the total as it is now: the iterator may have come back here. So in all that follows
      let total := (← st.get)[0]!
      let t ← if total matches .unbound then pure x else if s[2]! matches .none then binop .add total x else call s[2]! #[total, x]
      st.modify (·.set! 0 t)
      return some t
  reduce "accumulate" fun v s => do
    if !(s[3]! matches .none) then
      let it ← call (iterT "chain") #[.tuple #[s[3]!], s[1]!]
      return .tuple #[typeOf v, .tuple #[it, s[2]!], .none]
    if s[0]! matches .none then
      let it ← call (iterT "chain") #[.tuple #[s[0]!], s[1]!]
      return .tuple #[iterT "islice", .tuple #[← call (typeOf v) #[it, s[2]!], .int 1, .none]]
    return .tuple #[typeOf v, .tuple #[s[1]!, s[2]!], if s[0]! matches .unbound then .none else s[0]!]
  setstate "accumulate" fun st x => st.modify (·.set! 0 (if x matches .none then .unbound else x))

  new "batched" "iterable, n" fun c a => do
    let n ← ssize a[1]!
    if n < 1 then valueError "n must be at least one"
    mk c "batched" #[← getIter a[0]!, .int n] fun st => do
      let s ← st.get
      if s.isEmpty then return none
      let mut out := #[]
      for _ in [0:nat s[1]!] do
        match ← (try next? s[0]! catch e => st.set #[]; throw e) with
        | some x => out := out.push x
        | none => break
      if out.isEmpty then st.set #[]
      return if out.isEmpty then none else some (.tuple out)

  -- current iterator, source of iterables
  let chain (c src : Value) : M Value := mk c "chain" #[.unbound, src] chainNext
  regStatic (iterT "chain") "__new__" fun a kw => do
    if !kw.isEmpty && !(← ownInit a[0]!) then typeError "chain() takes no keyword arguments"
    chain a[0]! (← getIter (.tuple (a.extract 1 a.size)))
  regSClass (iterT "chain") "from_iterable" "iterable, /" fun c a => do chain c (← getIter a[0]!)
  regClass (iterT "chain") "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  reduce "chain" fun v s => do
    if s.isEmpty then return .tuple #[typeOf v, .tuple #[]]
    return .tuple #[typeOf v, .tuple #[], .tuple (if s[0]! matches .unbound then #[s[1]!] else #[s[1]!, s[0]!])]
  setstate "chain" fun st x => do
    let .tuple xs := x.prim | typeError "state is not a tuple"
    if xs.isEmpty || xs.size > 2 then typeError s!"function takes at {if xs.isEmpty then "least 1 argument" else "most 2 arguments"} ({xs.size} given)"
    for x in xs do if (← special x "__next__").isNone then typeError "Arguments must be iterators."
    st.set #[xs[1]?.getD .unbound, xs[0]!]

  let combos (kind : String) (repl : Bool) := do
    new kind "iterable, r" fun c a => do
      let pool ← toArr a[0]!
      let r ← ssize a[1]!
      if r < 0 then valueError "r must be non-negative"
      let r := r.toNat
      -- room for `r` places, even where nothing will come
      sizeOk r 8
      let n := pool.size
      let dead := if repl then n == 0 && r > 0 else r > n
      let last ← mkCell #[]
      mk c kind (if dead then #[.tuple pool, .int r, .none] else #[.tuple pool, .int r, ints (if repl then Array.replicate r 0 else Array.range r), .bool true])
        fun st => .of (.ok <$> comboNext (if repl then 0 else 1) st last)
    reduce kind fun v s => do
      if s.size == 2 then return .tuple #[typeOf v, .tuple #[.tuple #[], s[1]!]]
      if s.size == 3 || s[3]! matches .bool true then return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!]]
      return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!], s[2]!]
    setstate kind fun st x => do
      let s ← st.get
      let xs := match x.prim with | .tuple a => a | _ => #[]
      let n := (arr s[0]!).size
      let r := nat s[1]!
      if !(x.prim matches .tuple _) || xs.size != r then valueError "invalid arguments"
      let mut ix := #[]
      for x in xs, i in [0:r] do
        let v ← index x
        ix := ix.push (min (max v 0) (if repl then (n : Int) - 1 else Int.ofNat (i + n) - Int.ofNat r)).toNat
      -- one at its end stays there
      st.set (if s.size < 4 then s.extract 0 2 else #[s[0]!, s[1]!, ints ix, .none])
  combos "combinations" false
  combos "combinations_with_replacement" true

  new "permutations" "iterable, r=" fun c a => do
    let pool ← toArr a[0]!
    let n := pool.size
    let r ← match a[1]! with
      | .unbound | .none => pure n
      | v => match v.prim with
        | .int k => if k < 0 then valueError "r must be non-negative" else pure k.toNat
        | _ => typeError "Expected int as r"
    sizeOk r 8
    let last ← mkCell #[]
    mk c "permutations" (if r > n then #[.tuple pool, .int r, .none] else
        #[.tuple pool, .int r, ints (Array.range n), ints ((Array.range r).map (n - ·)), .bool true]) fun st => .of (.ok <$> permNext st last)
  reduce "permutations" fun v s => do
    if s.size == 2 then return .tuple #[typeOf v, .tuple #[.tuple #[], s[1]!]]
    if s.size == 3 || s[4]! matches .bool true then return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!]]
    return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!], .tuple #[s[2]!, s[3]!]]
  setstate "permutations" fun st x => do
    let s ← st.get
    let .tuple #[a, b] := x.prim | typeError "state is not a tuple"
    let n := (arr s[0]!).size
    let r := nat s[1]!
    if (arr a).size != n || (arr b).size != r then valueError "invalid arguments"
    let ix ← (arr a).mapM fun x => return (min (max (← stateInt x) 0) ((n : Int) - 1)).toNat
    let mut cy := #[]
    for x in arr b, i in [0:r] do cy := cy.push (min (max (← stateInt x) 1) ((n : Int) - i)).toNat
    st.set (if s.size < 5 then s.extract 0 2 else #[s[0]!, s[1]!, ints ix, ints cy, .none])

  -- the indices stand in memory of their own
  for (k, base) in [("combinations", 56), ("combinations_with_replacement", 56), ("permutations", 64), ("product", 48)] do
    regS (iterT k) "__sizeof__" "" fun v _ => do
      let s ← (← itState v).get
      let p := (arr s[0]!).size
      return .int (base + 8 * (if k == "product" then p else if k == "permutations" then p + nat s[1]! else nat s[1]!) : Nat)

  -- pools, number of the item, first, last item; the indices are the digits of the number, in the bases that the sizes of the pools give
  let digits (pools : Array Value) (n : Nat) : Array Nat × Nat := Id.run do
    let mut n := n
    let mut ds := Array.replicate pools.size 0
    for k in [0:pools.size] do
      let i := pools.size - 1 - k
      let m := (arr pools[i]!).size
      ds := ds.set! i (n % m)
      n := n / m
    return (ds, n)
  let prod (c : Value) (pools : Array Value) : M Value :=
    mk c "product" (if pools.any fun p => (arr p).isEmpty then #[.tuple pools] else #[.tuple pools, .int 0, .bool true]) fun st => st.modifyGet fun s =>
      if s.size < 3 then (none, s) else
      let first := s[2]! matches .bool true
      let n := if first then 0 else nat s[1]! + 1
      match s[3]? with
      | some last =>
        let s := s.set! 3 .none
        let pools := arr s[0]!
        match prodNext pools (arr last) n pools.size with
        | some a => let v := Value.tuple a; (some v, (s.set! 1 (.int n)).set! 3 v)
        | none => (none, #[s[0]!])
      | none =>
        let pools := arr s[0]!
        let (ds, over) := digits pools n
        if over != 0 then (none, #[s[0]!]) else
        let v := Value.tuple ((pools.zip ds).map fun (p, d) => (arr p)[d]!)
        (some v, #[s[0]!, .int n, .bool false, v])
  regStatic (iterT "product") "__new__" fun a kw => do
    if kw.size > 1 then typeError s!"product() takes at most 1 keyword argument ({kw.size} given)"
    for (k, _) in kw do if k != "repeat" then typeError s!"'{k}' is an invalid keyword argument for product()"
    let n ← match kw.find "repeat" with | none => pure 1 | some v => ssize v
    if n < 0 then valueError "repeat argument cannot be negative"
    let args := a.extract 1 a.size
    if args.size * n.toNat > 0xFFFFFFFFFFFFFFF then raise "OverflowError" "repeat argument too large"
    let ps ← if n == 0 then pure #[] else args.mapM fun x => return Value.tuple (← toArr x)
    sizeOk (ps.size * n.toNat) 8
    let pools := if ps.isEmpty then #[] else repArr ps n
    prod a[0]! pools
  reduce "product" fun v s => do
    if s.size < 3 then return .tuple #[typeOf v, .tuple #[.tuple #[]]]
    if s[2]! matches .bool true then return .tuple #[typeOf v, s[0]!]
    return .tuple #[typeOf v, s[0]!, ints (digits (arr s[0]!) (nat s[1]!)).1]
  setstate "product" fun st x => do
    let s ← st.get
    let pools := arr s[0]!
    if (arr x.prim).size != pools.size then valueError "invalid arguments"
    if pools.any fun p => (arr p).isEmpty then st.set #[s[0]!]; return
    let mut n := 0
    for x in arr x.prim, p in pools do n := n * (arr p).size + (min (max (← stateInt x) 0) (((arr p).size : Int) - 1)).toNat
    st.set #[s[0]!, .int n, .bool false]

  new "compress" "data, selectors" fun c a => do
    mk c "compress" #[← getIter a[0]!, ← getIter a[1]!] fun st => do
      let s ← st.get
      repeat
        let some x ← iterNext? s[0]! | return none
        let some k ← iterNext? s[1]! | return none
        if ← truthy k then return some x
      return none
  reduce "compress" fun v s => return .tuple #[typeOf v, .tuple s]

  -- next value, step
  new "count" "start=, step=" fun c a => do
    let isN (v : Value) : M Bool := do
      match v.prim with
      | .int _ | .float _ | .bool _ | .complex .. => return true
      | _ => return (← special v "__add__").isSome && ((← special v "__index__").isSome || (← special v "__float__").isSome || (← special v "__complex__").isSome || (← tryAttr v "numerator").isSome || (← tryAttr v "as_tuple").isSome)  -- read anyway: only looked up
    let x := dUnb a[0]! (.int 0)
    let d := dUnb a[1]! (.int 1)
    if !(← isN x) || !(← isN d) then typeError "a number is required"
    mk c "count" #[x, d] fun st => do
      let s ← st.get
      let n ← match s[0]!, s[1]! with
        | .int a, .int b => pure (Value.int (a + b))
        | a, b => binop .add a b
      st.set #[n, s[1]!]
      return some s[0]!
  regS (iterT "count") "__repr__" "" fun v _ => do
    let s ← (← itState v).get
    let n ← shortName v
    let x ← reprV s[0]!
    if s[1]! matches .int 1 then return mkText s!"{n}({x})" else return mkText s!"{n}({x}, {← reprV s[1]!})"
  reduce "count" fun v s => return .tuple #[typeOf v, .tuple (if s[1]! matches .int 1 then #[s[0]!] else s)]

  -- iterator (`None` once exhausted), saved items, position in them, saved items cover the iterator's
  new "cycle" "iterable, /" fun c a => do
    mk c "cycle" #[← getIter a[0]!, ← mkList #[], .int 0, .bool false] fun st => do
      let s ← st.get
      let .list l := s[1]! | return none
      if !(s[0]! matches .none) then
        if let some x ← next? s[0]! then
          if !(s[3]! matches .bool true) then (l.ref (Array Value)).modify (·.push x)
          return some x
        st.modify (·.set! 0 .none)
      let xs ← rdList l
      if xs.isEmpty then return none
      let i := nat (← st.get)[2]!
      let some x := xs[i]? | return none
      st.modify (·.set! 2 (.int (if i + 1 ≥ xs.size then 0 else i + 1 : Nat)))
      return some x
  reduce "cycle" fun v s => do
    if s[0]! matches .none then
      let it ← getIter s[1]!
      if nat s[2]! != 0 then discard <| callMeth it "__setstate__" #[s[2]!]
      return .tuple #[typeOf v, .tuple #[it], .tuple #[s[1]!, .bool true]]
    return .tuple #[typeOf v, .tuple #[s[0]!], .tuple #[s[1]!, s[3]!]]
  setstate "cycle" fun st x => do
    let .tuple xs := x.prim | typeError "state is not a tuple"
    if xs.size != 2 then typeError s!"function takes exactly 2 arguments ({xs.size} given)"
    if !(xs[0]!.prim matches .list _) then typeError s!"argument 1 must be list, not {← typeName xs[0]!}"
    let first := (← cInt xs[1]!) != 0
    st.modify fun s => #[s[0]!, xs[0]!.prim, .int 0, .bool first]

  new "dropwhile" "predicate, iterable, /" fun c a => do
    mk c "dropwhile" #[a[0]!, ← getIter a[1]!, .bool false] fun st => do
      let s ← st.get
      repeat
        let some x ← iterNext? s[1]! | return none
        if (← st.get)[2]! matches .bool true then return some x
        if !(← truthy (← call s[0]! #[x])) then
          st.modify (·.set! 2 (.bool true))
          return some x
      return none
  new "takewhile" "predicate, iterable, /" fun c a => do
    mk c "takewhile" #[a[0]!, ← getIter a[1]!, .bool false] fun st => do
      let s ← st.get
      if s[2]! matches .bool true then return none
      let some x ← iterNext? s[1]! | return none
      if ← truthy (← call s[0]! #[x]) then return some x
      st.modify (·.set! 2 (.bool true))
      return none
  for k in ["dropwhile", "takewhile"] do
    reduce k fun v s => return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!], .int (if s[2]! matches .bool true then 1 else 0)]
    setstate k fun st x => do let b ← truthy x; st.modify (·.set! 2 (.bool b))
  new "filterfalse" "function, iterable, /" fun c a => do
    mk c "filterfalse" #[a[0]!, ← getIter a[1]!] fun st => do
      let s ← st.get
      repeat
        let some x ← iterNext? s[1]! | return none
        if !(← truthy (← if s[0]! matches .none then pure x else call s[0]! #[x])) then return some x
      return none
  reduce "filterfalse" fun v s => return .tuple #[typeOf v, .tuple s]
  new "starmap" "function, iterable, /" fun c a => do
    mk c "starmap" #[a[0]!, ← getIter a[1]!] fun st => do
      let s ← st.get
      let some x ← iterNext? s[1]! | return none
      return some (← call s[0]! (← toArr x))
  reduce "starmap" fun v s => return .tuple #[typeOf v, .tuple s]

  -- iterator, key function, target key, current key, current value, number of the current group
  let step (st : Cell (Array Value)) : M Bool := do
    let s ← st.get
    let some x ← next? s[0]! | return false
    let k ← if s[1]! matches .none then pure x else call s[1]! #[x]
    st.modify fun s => (s.set! 3 k).set! 4 x
    return true
  -- group of `parent` for `key`, from now on its current one
  let grouper (st : Cell (Array Value)) (key : Value) : M Value := do
    -- stands for the `groupby` object, whose state it shares
    let parent ← mkIter "groupby" (.fn (return none) st)
    let id := nat ((← st.get)[5]!) + 1
    st.modify (·.set! 5 (.int id))
    let gs ← mkCell #[parent, key, .int id]
    mkIter "_grouper" (.fn (do
      let #[parent, key, .int id] ← gs.get | return none
      let st ← itState parent
      let s ← st.get
      if nat s[5]! != id.toNat then return none
      if s[4]! matches .unbound then
        let some x ← next? s[0]! | return none
        let k ← if s[1]! matches .none then pure x else call s[1]! #[x]
        -- the usual item, which is given at once: comparing ran nothing, and nobody left an item meanwhile
        let same := match keyEqFast key k with | some b => b | none => false
        if same then if let #[_, _, _, .unbound, .unbound, _] ← st.get then return some x
        st.modify fun s => (s.set! 3 k).set! 4 x
      let s ← st.get
      if !((← key.is s[3]!)) then if !(← eqv key s[3]!) then return none
      let v := (← st.get)[4]!
      st.modify fun s => (s.set! 4 .unbound).set! 3 .unbound
      return if v matches .unbound then none else some v) gs)
  new "groupby" "iterable, key=" fun c a => do
    mk c "groupby" #[← getIter a[0]!, dUnb a[1]! .none, .unbound, .unbound, .unbound, .int 0] fun st => do
      st.modify fun s => s.set! 5 (.int (nat s[5]! + 1 : Nat))
      repeat
        let s ← st.get
        if s[3]! matches .unbound then pure ()
        else if s[2]! matches .unbound then break
        else if !((← s[2]!.is s[3]!)) then if !(← eqv s[2]! s[3]!) then break
        if !(← step st) then return none
      let key := (← st.get)[3]!
      st.modify (·.set! 2 key)
      return some (.tuple #[key, ← grouper st key])
  reduce "groupby" fun v s => do
    if s.any (· matches .unbound) then return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!]]
    return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!], .tuple #[s[4]!, s[2]!, s[3]!]]
  setstate "groupby" fun st x => do
    let .tuple #[v, t, k] := x.prim | typeError "state is not a tuple"
    st.modify fun s => ((s.set! 4 v).set! 2 t).set! 3 k
  regNew (iterT "_grouper") "parent, tgtkey, /" fun _ a => do
    if !(a[0]!.prim matches .iter "groupby" _) then typeError s!"argument 1 must be itertools.groupby, not {← typeName a[0]!}"
    grouper (← itState a[0]!) a[1]!
  regN (iterT "_grouper") "__reduce__" 0 0 fun a => do
    let gs ← (← itState a[0]!).get
    let #[parent, key, .int id] := gs | return .none
    if nat ((← (← itState parent).get)[5]!) != id.toNat then
      return .tuple #[← getattr (.module builtinsD) "iter", .tuple #[.tuple #[]]]
    return .tuple #[iterT "_grouper", .tuple #[parent, key]]

  -- iterator (`None` once exhausted), next index, stop, step, items consumed
  regStatic (iterT "islice") "__new__" fun a kw => do
    if !kw.isEmpty && !(← ownInit a[0]!) then typeError "islice() takes no keyword arguments"
    if a.size < 3 || a.size > 5 then typeError s!"islice expected at {if a.size < 3 then "least 2" else "most 4"} arguments, got {a.size - 1}"
    let ix (v : Value) (d : Option Nat) (m : String) : M (Option Nat) := do
      if v matches .none then return d
      let n ← try index? v catch e => if ← isExc e "Exception" then pure none else throw e
      match n with
      | some n => if n < 0 || n > 0x7FFFFFFFFFFFFFFF then big v m else return some n.toNat
      | none => valueError m
    let stopMsg := "Stop argument for islice() must be None or an integer: 0 <= x <= sys.maxsize."
    let (start, stop) ← if a.size == 3 then pure (0, ← ix a[2]! none stopMsg) else do
      let stop ← ix a[3]! none stopMsg
      let m := "Indices for islice() must be None or an integer: 0 <= x <= sys.maxsize."
      pure ((← ix a[2]! (some 0) m).getD 0, stop)
    let step := (← ix (opt a 4) (some 1) "Step for islice() must be a positive integer or None.").getD 1
    if step == 0 then valueError "Step for islice() must be a positive integer or None."
    let sv : Value := match stop with | some n => .int n | none => .none
    mk a[0]! "islice" #[← getIter a[1]!, .int start, sv, .int step, .int 0] fun st => do
      let #[it, _, stop, _, _] ← st.get | return none
      if it matches .none then return none
      let over : M (Option Value) := do st.modify (·.set! 0 .none); return none
      repeat
        let #[_, next, _, _, cnt] ← st.get | return none
        if nat cnt ≥ nat next then break
        if (← nextOr it (discard over)).isNone then return ← over
        st.modify fun s => let n := nat s[4]!; s.set! 4 (.int (n + 1 : Nat))
      if let .int stop := stop then if (nat (← st.get)[4]! : Int) ≥ stop then return ← over
      match ← nextOr it (discard over) with
      | none => over
      | some x =>
        st.modify fun s =>
          let n := nat s[1]! + nat s[3]!
          let n := match s[2]! with | .int stop => min n stop.toNat | _ => n
          let cnt := nat s[4]!
          (s.set! 1 (.int n)).set! 4 (.int (cnt + 1 : Nat))
        return some x
  reduce "islice" fun v s => do
    if s[0]! matches .none then return .tuple #[typeOf v, .tuple #[← getIter (← mkList #[]), .int 0], .int 0]
    return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!, s[2]!, s[3]!], s[4]!]
  setstate "islice" fun st x => do let n ← stateInt x; st.modify (·.set! 4 (.int n))

  new "pairwise" "iterable, /" fun c a => do
    mk c "pairwise" #[← getIter a[0]!, .unbound] fun st => do
      let s ← st.get
      if s.isEmpty then return none
      let mut old := s[1]!
      if old matches .unbound then
        match ← nextOr s[0]! (st.set #[]) with
        | some x =>
          old := x
          if (← st.get).isEmpty then return none
          st.modify (·.set! 1 x)
        | none => st.set #[]; return none
      match ← nextOr s[0]! (st.set #[]) with
      | some x => st.modify fun s => if s.isEmpty then s else s.set! 1 x
                  return some (.tuple #[old, x])
      | none => st.set #[]; return none

  -- object, remaining count (`none` for ever)
  new "repeat" "object, times=" fun c a => do
    let n ← match a[1]! with | .unbound => pure Value.none | v => return ← mk c "repeat" #[a[0]!, .int (max 0 (← ssize v))] repStep
    mk c "repeat" #[a[0]!, n] repStep
  regS (iterT "repeat") "__repr__" "" fun v _ => do
    let s ← (← itState v).get
    let n ← shortName v
    let x ← reprV s[0]!
    if s[1]! matches .none then return mkText s!"{n}({x})" else return mkText s!"{n}({x}, {← reprV s[1]!})"
  regS (iterT "repeat") "__length_hint__" "" fun v _ => do
    let s ← (← itState v).get
    if s[1]! matches .none then typeError "len() of unsized object" else return s[1]!
  reduce "repeat" fun v s => return .tuple #[typeOf v, .tuple (if s[1]! matches .none then #[s[0]!] else s)]

  -- iterators (`None` for one that is exhausted), fill value, how many are left
  regStatic (iterT "zip_longest") "__new__" fun a kw => do
    for (k, _) in kw do if k != "fillvalue" then typeError "zip_longest() got an unexpected keyword argument"
    namedOnce kw "zip_longest()"
    let its ← (a.extract 1 a.size).mapM getIter
    let last ← mkCell #[]
    mk a[0]! "zip_longest" #[.tuple its, (kw.find "fillvalue").getD .none, .int its.size] fun st => do
      let n := its.size
      if nat (← st.get)[2]! == 0 then return none
      let (out', mine) ← lend last n
      let mut out := out'
      for i in [0:n] do
        let #[.tuple its, fill, _] ← st.get | return none
        match its[i]! with
        | .none => out := out.set! i fill
        | it => match ← (try next? it catch e => st.modify (·.set! 2 (.int 0)); throw e) with
          | some x => out := out.set! i x
          | none =>
            let #[.tuple its, fill, left] ← st.get | return none
            let left := nat left - 1
            st.set #[.tuple (if left == 0 then its else its.set! i .none), fill, .int left]
            if left == 0 then return none
            out := out.set! i fill
      if mine then last.set out
      return some (.tuple out)
  reduce "zip_longest" fun v s => return .tuple #[typeOf v, .tuple ((arr s[0]!).map fun i => if i matches .none then .tuple #[] else i), s[1]!]
  setstate "zip_longest" fun st x => st.modify (·.set! 1 x)

  -- tee: iterators over a shared chain of blocks (`_tee_dataobject`): the source, up to 57 of its values, the next block, and whether the source is
  -- being asked for a value (`running`), when it may come back here, or another thread
  let isTee (v : Value) : Bool := isCls (typeOf v) (iterT "_tee")
  -- an object of its own, for weak references
  let weakly (v : Value) : M Value := return .obj (iterT "_tee") (← mkU Dict.empty) v
  let blockOf (src : Value) : M Value := do mkInst teeDataT #[src, ← mkList #[], Value.none, Value.bool false]
  let teeOf (block i : Value) : M Value := do weakly <| ← mk (iterT "_tee") "_tee" #[block, i] fun st => do
    if (← st.get)[1]! matches .int 57 then
      let c ← payload (Array Value) (← st.get)[0]!
      if (← c.get)[2]! matches .none then
        let b ← blockOf (← c.get)[0]!
        c.modify (·.set! 2 b)
      st.set #[(← c.get)[2]!, .int 0]
    let s ← st.get
    let i := match s[1]! with | .int i => i.toNat | _ => 0
    let c ← payload (Array Value) s[0]!
    let .list l := (← c.get)[1]! | return none
    if i < (← rdList l).size then
      let x := (← rdList l)[i]!
      st.set #[s[0]!, .int (i + 1 : Nat)]
      return some x
    if (← c.get)[3]! matches .bool true then raise "RuntimeError" "cannot re-enter the tee iterator"
    c.modify (·.set! 3 (.bool true))
    let r ← try next? (← c.get)[0]! catch e => c.modify (·.set! 3 (.bool false)); throw e
    c.modify (·.set! 3 (.bool false))
    if let some x := r then
      listPush l x
      st.set #[s[0]!, .int (i + 1 : Nat)]
    return r
  regNew (iterT "_tee") "iterable, /" fun _ a => do
    let it ← getIter a[0]!
    if isTee it then callMeth it "__copy__" #[] else teeOf (← blockOf it) (.int 0)
  regS (iterT "_tee") "__copy__" "" fun v _ => do let s ← (← itState v).get; teeOf s[0]! s[1]!
  reduce "_tee" fun v s => return .tuple #[typeOf v, .tuple #[.tuple #[]], .tuple #[s[0]!, s[1]!]]
  setstate "_tee" fun st x => do
    let .tuple #[d, i] := x | typeError "state is not a 2-tuple"
    if !isCls (typeOf d) teeDataT then typeError s!"argument 1 must be itertools._tee_dataobject, not {← typeName d}"
    let i ← cInt i
    if i < 0 || i > 57 then valueError "Index out of range"
    st.set #[d, .int i]
  regNew teeDataT "iterable, values, next, /" fun _ a => do
    let .list l := a[1]!.prim | typeError s!"_tee_dataobject() argument 2 must be list, not {← typeName a[1]!}"
    let xs ← rdList l
    let next := a[2]!
    if xs.size > 57 || (!(next matches .none) && (xs.size < 57 || !isCls (typeOf next) teeDataT)) then valueError "Invalid arguments"
    mkInst teeDataT #[a[0]!, ← mkList xs, next, .bool false]
  regS teeDataT "__reduce__" "" fun v _ => do
    issue "DeprecationWarning" "Pickle, copy, and deepcopy support will be removed from itertools in Python 3.14."
    let a ← (← payload (Array Value) v).get
    return .tuple #[typeOf v, .tuple #[a[0]!, ← mkList (← toArr a[1]!), a[2]!]]
  setFlags (iterT "_tee") (weak := true)
  for k in ["accumulate", "batched", "chain", "combinations", "combinations_with_replacement", "compress", "count", "cycle", "dropwhile", "filterfalse",
      "groupby", "_grouper", "islice", "pairwise", "permutations", "product", "repeat", "starmap", "takewhile", "_tee", "zip_longest"] do
    let t := iterT k
    -- the generic hint does not apply
    if k != "repeat" then if let .cls r := t then modDict (← rdCls r).ns (·.eraseStr "__length_hint__")
    if ["batched", "pairwise"].contains k then if let .cls r := t then modDict (← rdCls r).ns fun d => (d.eraseStr "__reduce__").eraseStr "__setstate__"
    if ["compress", "count", "filterfalse", "starmap", "repeat", "_grouper"].contains k then if let .cls r := t then modDict (← rdCls r).ns (·.eraseStr "__setstate__")
  defMod "itertools" do
    let pub := ["accumulate", "batched", "chain", "combinations", "combinations_with_replacement", "compress", "count", "cycle", "dropwhile", "filterfalse",
      "groupby", "_grouper", "islice", "pairwise", "permutations", "product", "repeat", "starmap", "takewhile", "_tee", "zip_longest"]
    return pub.map (fun n => (n, iterT n)) ++ [("_tee_dataobject", teeDataT), 
      ← fnS "itertools" "tee" "iterable, n=, /" fun a => do
        let n ← match a[1]! with | .unbound => pure 2 | v => ssize v
        if n < 0 then valueError "n must be >= 0"
        if n == 0 then return .tuple #[]
        sizeOk n.toNat 8
        let it ← getIter a[0]!
        let first ← match ← tryAttr it "__copy__" with
          | some _ => pure it
          | none => teeOf (← blockOf it) (.int 0)
        let mut out := #[first]
        if (← first.is it) then out := #[← callMeth first "__copy__" #[]]
        for _ in [1:n.toNat] do out := out.push (← callMeth first "__copy__" #[])
        return .tuple out]
where
  repStep (st : Cell (Array Value)) : M (Option Value) := do
    let s ← st.get
    match s[1]! with
    | .int n => if n ≤ 0 then return none else st.set #[s[0]!, .int (n - 1)]; return some s[0]!
    | _ => return some s[0]!

initialize initItertools

end LeanPython.VM
