/- `itertools`. -/
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM

/-- State of an iterator defined with `Iter.fn`. -/
def itState (v : Value) : M (Cell (Array Value)) := do
  match v.prim with
  | .iter _ r => match ← (r.ref Iter).get with | .fn _ s => return s | _ => typeError "bad iterator"
  | _ => typeError "bad iterator"

def initItertools : BaseIO Unit := do
  let mk (cls : Value) (kind : String) (state : Array Value) (step : Cell (Array Value) → M (Option Value)) : M Value := do
    let st ← mkCell state
    wrapAs cls (iterT kind) (← mkIter kind (.fn (step st) st))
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
      let some x ← next? s[1]! | return none
      let t ← if s[0]! matches .unbound then pure x else if s[2]! matches .none then binop .add s[0]! x else call s[2]! #[s[0]!, x]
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
        match ← next? s[0]! with
        | some x => out := out.push x
        | none => break
      if out.size < nat s[1]! then st.set #[]
      return if out.isEmpty then none else some (.tuple out)

  -- current iterator, source of iterables
  let chain (c src : Value) : M Value := mk c "chain" #[.unbound, src] fun st => do
    repeat
      let s ← st.get
      if s.isEmpty then return none
      match s[0]! with
      | .unbound =>
        let src := s[1]!
        match ← (try next? src catch e => st.set #[]; throw e) with
        | none => st.set #[]; return none
        | some x =>
          let it ← try getIter x catch e => st.set #[]; throw e
          st.set #[it, src]
      | it => match ← next? it with
        | some x => return some x
        | none => st.modify fun s => if s.isEmpty then s else s.set! 0 .unbound
    return none
  regStatic (iterT "chain") "__new__" fun a kw => do
    if !kw.isEmpty && isCls a[0]! (iterT "chain") then typeError "chain() takes no keyword arguments"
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

  -- pool, indices (`none` before the first result), last result emptied at the end
  let combos (kind : String) (repl : Bool) := do
    new kind "iterable, r" fun c a => do
      let pool ← toArr a[0]!
      let r ← ssize a[1]!
      if r < 0 then valueError "r must be non-negative"
      let r := r.toNat
      let n := pool.size
      let dead := if repl then n == 0 && r > 0 else r > n
      mk c kind (if dead then #[.tuple pool, .int r] else #[.tuple pool, .int r, ints (if repl then Array.replicate r 0 else Array.range r), .bool true]) fun st => do
        let s ← st.get
        if s.size < 4 then return none
        let pool := arr s[0]!
        let n := pool.size
        let r := nat s[1]!
        if s[3]! matches .bool true then
          st.modify (·.set! 3 (.bool false))
          return some (.tuple ((arr s[2]!).map fun i => pool[nat i]!))
        let mut ix := (arr s[2]!).map nat
        let mut i := r
        let mut found := false
        while i > 0 do
          i := i - 1
          if ix[i]! != (if repl then n - 1 else i + n - r) then found := true; break
        if !found then st.set #[s[0]!, s[1]!]; return none
        let v := ix[i]! + 1
        for j in [i:r] do ix := ix.set! j (if repl then v else v + (j - i))
        st.modify (·.set! 2 (ints ix))
        return some (.tuple (ix.map (pool[·]!)))
    reduce kind fun v s => do
      if s.size < 4 then return .tuple #[typeOf v, .tuple #[.tuple #[], s[1]!]]
      if s[3]! matches .bool true then return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!]]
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
      st.set #[s[0]!, s[1]!, ints ix, .bool false]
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
    mk c "permutations" (if r > n then #[.tuple pool, .int r] else
        #[.tuple pool, .int r, ints (Array.range n), ints ((Array.range r).map (n - ·)), .bool true]) fun st => do
      let s ← st.get
      if s.size < 5 then return none
      let pool := arr s[0]!
      let r := nat s[1]!
      if s[4]! matches .bool true then
        st.modify (·.set! 4 (.bool false))
        return some (.tuple (pool.extract 0 r))
      let mut ix := (arr s[2]!).map nat
      let mut cy := (arr s[3]!).map nat
      let n := pool.size
      let mut i := r
      while i > 0 do
        i := i - 1
        let k := cy[i]! - 1
        if k == 0 then
          ix := ix.extract 0 i ++ ix.extract (i + 1) n ++ #[ix[i]!]
          cy := cy.set! i (n - i)
        else
          cy := cy.set! i k
          let (x, y) := (ix[i]!, ix[n - k]!)
          ix := (ix.set! i y).set! (n - k) x
          st.set #[s[0]!, s[1]!, ints ix, ints cy, .bool false]
          return some (.tuple ((ix.extract 0 r).map (pool[·]!)))
      st.set #[s[0]!, s[1]!]
      return none
  reduce "permutations" fun v s => do
    if s.size < 5 then return .tuple #[typeOf v, .tuple #[.tuple #[], s[1]!]]
    if s[4]! matches .bool true then return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!]]
    return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!], .tuple #[s[2]!, s[3]!]]
  setstate "permutations" fun st x => do
    let s ← st.get
    let .tuple #[a, b] := x.prim | typeError "state is not a tuple"
    let n := (arr s[0]!).size
    let r := nat s[1]!
    if (arr a).size != n || (arr b).size != r then valueError "invalid arguments"
    let ix ← (arr a).mapM fun x => return (min (max (← index x) 0) ((n : Int) - 1)).toNat
    let mut cy := #[]
    for x in arr b, i in [0:r] do cy := cy.push (min (max (← index x) 1) ((n : Int) - i)).toNat
    st.set #[s[0]!, s[1]!, ints ix, ints cy, .bool false]

  -- pools, indices, first
  let prod (c : Value) (pools : Array Value) (ix : Array Nat) (first : Bool) : M Value :=
    mk c "product" (if pools.any fun p => (arr p).isEmpty then #[.tuple pools] else #[.tuple pools, ints ix, .bool first]) fun st => do
      let s ← st.get
      if s.size < 3 then return none
      let pools := (arr s[0]!).map arr
      let mut ix := (arr s[1]!).map nat
      if s[2]! matches .bool true then st.modify (·.set! 2 (.bool false))
      else
        let mut i := ix.size
        let mut found := false
        while i > 0 do
          i := i - 1
          if ix[i]! + 1 < pools[i]!.size then
            ix := ix.set! i (ix[i]! + 1)
            found := true
            break
          ix := ix.set! i 0
        if !found then st.set #[s[0]!]; return none
        st.set #[s[0]!, ints ix, .bool false]
      return some (.tuple ((Array.range ix.size).map fun k => pools[k]![ix[k]!]!))
  regStatic (iterT "product") "__new__" fun a kw => do
    for (k, _) in kw do if k != "repeat" then typeError s!"'{k}' is an invalid keyword argument for product()"
    let n ← match kw.find "repeat" with | none => pure 1 | some v => ssize v
    if n < 0 then valueError "repeat argument cannot be negative"
    let args := a.extract 1 a.size
    if args.size * n.toNat > 0xFFFFFFFFFFFFFFF then raise "OverflowError" "repeat argument too large"
    let ps ← if n == 0 then pure #[] else args.mapM fun x => return Value.tuple (← toArr x)
    let pools := if ps.isEmpty then #[] else repArr ps n
    prod a[0]! pools (Array.replicate pools.size 0) true
  reduce "product" fun v s => do
    if s.size < 3 then return .tuple #[typeOf v, .tuple #[.tuple #[]]]
    if s[2]! matches .bool true then return .tuple #[typeOf v, s[0]!]
    return .tuple #[typeOf v, s[0]!, s[1]!]
  setstate "product" fun st x => do
    let s ← st.get
    let pools := arr s[0]!
    if (arr x.prim).size != pools.size then valueError "invalid arguments"
    let mut ix := #[]
    for x in arr x.prim, p in pools do ix := ix.push (min (max (← index x) 0) (((arr p).size : Int) - 1)).toNat
    st.set #[s[0]!, ints ix, .bool false]

  new "compress" "data, selectors" fun c a => do
    mk c "compress" #[← getIter a[0]!, ← getIter a[1]!] fun st => do
      let s ← st.get
      repeat
        let some x ← next? s[0]! | return none
        let some k ← next? s[1]! | return none
        if ← truthy k then return some x
      return none
  reduce "compress" fun v s => return .tuple #[typeOf v, .tuple s]

  -- next value, step
  new "count" "start=, step=" fun c a => do
    let isN (v : Value) : M Bool := do
      match v.prim with
      | .int _ | .float _ | .bool _ | .complex .. => return true
      | _ => return (← special v "__add__").isSome && ((← special v "__index__").isSome || (← special v "__float__").isSome || (← special v "__complex__").isSome || (← tryAttr v "numerator").isSome || (← tryAttr v "as_tuple").isSome)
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
    let n ← typeName v
    let x ← reprV s[0]!
    if s[1]! matches .int 1 then return .str s!"{n}({x})" else return .str s!"{n}({x}, {← reprV s[1]!})"
  reduce "count" fun v s => return .tuple #[typeOf v, .tuple (if s[1]! matches .int 1 then #[s[0]!] else s)]

  -- iterator, saved items, position in them, items are being replayed
  new "cycle" "iterable, /" fun c a => do
    mk c "cycle" #[← getIter a[0]!, ← mkList #[], .int 0, .bool false] fun st => do
      let s ← st.get
      let .list l := s[1]! | return none
      if !(s[3]! matches .bool true) then
        if !(s[0]! matches .none) then
          if let some x ← next? s[0]! then
            (l.ref (Array Value)).modify (·.push x)
            return some x
          st.modify (·.set! 0 .none)
      let xs ← rdList l
      if xs.isEmpty then return none
      let i := nat s[2]!
      let x := xs[i]!
      st.modify (·.set! 2 (.int (if i + 1 ≥ xs.size then 0 else i + 1 : Nat)))
      return some x
  reduce "cycle" fun v s => do
    let .list l := s[1]! | return .none
    let xs ← rdList l
    if s[0]! matches .none then
      let i := nat s[2]!
      return .tuple #[typeOf v, .tuple #[← getIter (← mkList (xs.extract i xs.size ++ xs.extract 0 i))], .tuple #[← mkList xs, .bool true]]
    return .tuple #[typeOf v, .tuple #[s[0]!], .tuple #[s[1]!, .bool false]]
  setstate "cycle" fun st x => do
    let .tuple xs := x.prim | typeError "state is not a tuple"
    if xs.size != 2 then typeError s!"function takes exactly 2 arguments ({xs.size} given)"
    if !(xs[0]!.prim matches .list _) then typeError s!"argument 1 must be list, not {← typeName xs[0]!}"
    let first ← truthy xs[1]!
    -- replayed items come from the iterator the first time
    st.modify fun s => (s.set! 1 xs[0]!.prim).set! 3 (.bool false)
    let _ := first
    if first then
      let s ← st.get
      let rest ← toArr s[0]!
      let .list l := xs[0]!.prim | return
      let all ← rdList l
      st.set #[.none, .list l, .int (if all.isEmpty then 0 else (all.size - rest.size) % all.size : Nat), .bool true]

  new "dropwhile" "predicate, iterable, /" fun c a => do
    mk c "dropwhile" #[a[0]!, ← getIter a[1]!, .bool false] fun st => do
      let s ← st.get
      repeat
        let some x ← next? s[1]! | return none
        if (← st.get)[2]! matches .bool true then return some x
        if !(← truthy (← call s[0]! #[x])) then
          st.modify (·.set! 2 (.bool true))
          return some x
      return none
  new "takewhile" "predicate, iterable, /" fun c a => do
    mk c "takewhile" #[a[0]!, ← getIter a[1]!, .bool false] fun st => do
      let s ← st.get
      if s[2]! matches .bool true then return none
      let some x ← next? s[1]! | return none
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
        let some x ← next? s[1]! | return none
        if !(← truthy (← if s[0]! matches .none then pure x else call s[0]! #[x])) then return some x
      return none
  reduce "filterfalse" fun v s => return .tuple #[typeOf v, .tuple s]
  new "starmap" "function, iterable, /" fun c a => do
    mk c "starmap" #[a[0]!, ← getIter a[1]!] fun st => do
      let s ← st.get
      let some x ← next? s[1]! | return none
      return some (← call s[0]! (← toArr x))
  reduce "starmap" fun v s => return .tuple #[typeOf v, .tuple s]

  -- iterator, key function, target key, current key, current value, id of the current group
  new "groupby" "iterable, key=" fun c a => do
    mk c "groupby" #[← getIter a[0]!, dUnb a[1]! .none, .unbound, .unbound, .unbound, .int 0] fun st => do
      let id := (nat ((← st.get)[5]!)) + 1
      st.modify (·.set! 5 (.int id))
      let step : M Bool := do
        let s ← st.get
        let some x ← next? s[0]! | return false
        let k ← if s[1]! matches .none then pure x else call s[1]! #[x]
        st.modify fun s => (s.set! 3 k).set! 4 x
        return true
      repeat
        let s ← st.get
        if s[3]! matches .unbound then pure ()
        else if s[2]! matches .unbound then break
        else if !(s[2]!.is s[3]!) then if !(← eqv s[2]! s[3]!) then break
        if !(← step) then return none
      let key := (← st.get)[3]!
      st.modify (·.set! 2 key)
      let gs ← mkCell #[key]
      let grp ← mkIter "_grouper" (.fn (do
        let s ← st.get
        if nat s[5]! != id then return none
        if s[4]! matches .unbound then if !(← step) then return none
        let s ← st.get
        let #[key] ← gs.get | return none
        if !(key.is s[3]!) then if !(← eqv key s[3]!) then return none
        let v := s[4]!
        st.modify (·.set! 4 .unbound)
        return some v) gs)
      return some (.tuple #[key, grp])
  reduce "groupby" fun v s => do
    if s[2]! matches .unbound then return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!]]
    return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!], .tuple #[s[4]!, s[2]!, s[3]!]]
  setstate "groupby" fun st x => do
    let .tuple #[v, t, k] := x.prim | typeError "state is not a tuple"
    st.modify fun s => ((s.set! 4 v).set! 2 t).set! 3 k
  reduce "_grouper" fun _ _ => return .tuple #[← getattr (.module builtinsD) "iter", .tuple #[.tuple #[]]]

  -- iterator, next index, stop, step, items consumed
  regStatic (iterT "islice") "__new__" fun a kw => do
    if !kw.isEmpty then typeError "islice() takes no keyword arguments"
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
      let s ← st.get
      if s.isEmpty then return none
      let next : Nat := nat s[1]!
      let mut cnt : Nat := nat s[4]!
      while Nat.blt cnt next do
        match ← next? s[0]! with
        | some _ => cnt := cnt + 1
        | none => st.set #[]; return none
        st.modify fun s => if s.isEmpty then s else s.set! 4 (.int cnt)
      if let .int stop := s[2]! then if (cnt : Int) ≥ stop then st.set #[]; return none
      match ← next? s[0]! with
      | none => st.set #[]; return none
      | some x =>
        let n := next + nat s[3]!
        let n := match s[2]! with | .int stop => min n stop.toNat | _ => n
        st.set #[s[0]!, .int n, s[2]!, s[3]!, .int (cnt + 1)]
        return some x
  reduce "islice" fun v s => do
    if s.isEmpty then return .tuple #[typeOf v, .tuple #[← getIter (← mkList #[]), .int 0], .int 0]
    return .tuple #[typeOf v, .tuple #[s[0]!, s[1]!, s[2]!, s[3]!], s[4]!]
  setstate "islice" fun st x => do let n ← index x; st.modify fun s => if s.isEmpty then s else s.set! 4 (.int n)

  new "pairwise" "iterable, /" fun c a => do
    mk c "pairwise" #[← getIter a[0]!, .unbound] fun st => do
      let s ← st.get
      if s.isEmpty then return none
      let mut old := s[1]!
      if old matches .unbound then
        match ← next? s[0]! with
        | some x =>
          old := x
          if (← st.get).isEmpty then return none
          st.modify (·.set! 1 x)
        | none => st.set #[]; return none
      match ← next? s[0]! with
      | some x => st.modify fun s => if s.isEmpty then s else s.set! 1 x
                  return some (.tuple #[old, x])
      | none => st.set #[]; return none

  -- object, remaining count (`none` for ever)
  new "repeat" "object, times=" fun c a => do
    let n ← match a[1]! with | .unbound => pure Value.none | v => return ← mk c "repeat" #[a[0]!, .int (max 0 (← ssize v))] repStep
    mk c "repeat" #[a[0]!, n] repStep
  regS (iterT "repeat") "__repr__" "" fun v _ => do
    let s ← (← itState v).get
    let n ← typeName v
    let x ← reprV s[0]!
    if s[1]! matches .none then return .str s!"{n}({x})" else return .str s!"{n}({x}, {← reprV s[1]!})"
  regS (iterT "repeat") "__length_hint__" "" fun v _ => do
    let s ← (← itState v).get
    if s[1]! matches .none then typeError "len() of unsized object" else return s[1]!
  reduce "repeat" fun v s => return .tuple #[typeOf v, .tuple (if s[1]! matches .none then #[s[0]!] else s)]

  -- iterators, fill value
  regStatic (iterT "zip_longest") "__new__" fun a kw => do
    for (k, _) in kw do if k != "fillvalue" then typeError "zip_longest() got an unexpected keyword argument"
    let its ← (a.extract 1 a.size).mapM getIter
    mk a[0]! "zip_longest" #[.tuple its, (kw.find "fillvalue").getD .none] fun st => do
      let s ← st.get
      let its := arr s[0]!
      let mut its' := its
      let mut out := #[]
      let mut left := (its.filter fun i => !(i matches .none)).size
      if left == 0 then return none
      for i in [0:its.size] do
        if its[i]! matches .none then out := out.push s[1]!
        else match ← (try next? its[i]! catch e => st.set #[.tuple #[], s[1]!]; throw e) with
          | some x => out := out.push x
          | none =>
            left := left - 1
            its' := its'.set! i .none
            st.set #[.tuple its', s[1]!]
            if left == 0 then return none
            out := out.push s[1]!
      return some (.tuple out)
  reduce "zip_longest" fun v s => return .tuple #[typeOf v, .tuple ((arr s[0]!).map fun i => if i matches .none then .tuple #[] else i), s[1]!]
  setstate "zip_longest" fun st x => st.modify (·.set! 1 x)

  -- tee: iterators over a shared chain of links; a link is a list, empty until read, then value and next link
  let running ← mkCell false
  let teeOf (src link : Value) : M Value := mk (iterT "_tee") "_tee" #[src, link] fun st => do
    let s ← st.get
    let .list l := s[1]! | return none
    match ← rdList l with
    | #[x, nx] => st.set #[s[0]!, nx]; return some x
    | #[_] => return none
    | _ =>
      if ← running.get then raise "RuntimeError" "cannot re-enter the tee iterator"
      running.set true
      let r ← try next? s[0]! catch e => running.set false; throw e
      running.set false
      match r with
      | some x =>
        let nx ← mkList #[]
        (l.ref (Array Value)).set #[x, nx]
        st.set #[s[0]!, nx]
        return some x
      | none => return none
  regNew (iterT "_tee") "iterable, /" fun _ a => do teeOf (← getIter a[0]!) (← mkList #[])
  regS (iterT "_tee") "__copy__" "" fun v _ => do let s ← (← itState v).get; teeOf s[0]! s[1]!
  setFlags (iterT "_tee") (weak := false)
  for k in ["accumulate", "batched", "chain", "combinations", "combinations_with_replacement", "compress", "count", "cycle", "dropwhile", "filterfalse",
      "groupby", "_grouper", "islice", "pairwise", "permutations", "product", "repeat", "starmap", "takewhile", "_tee", "zip_longest"] do
    let t := iterT k
    -- the generic hint does not apply
    if k != "repeat" then if let .cls r := t then modDict (← rdCls r).ns (·.eraseStr "__length_hint__")
    if ["batched", "pairwise", "_tee"].contains k then if let .cls r := t then modDict (← rdCls r).ns fun d => (d.eraseStr "__reduce__").eraseStr "__setstate__"
    if ["compress", "count", "filterfalse", "starmap", "repeat", "_grouper"].contains k then if let .cls r := t then modDict (← rdCls r).ns (·.eraseStr "__setstate__")
  defMod "itertools" do
    let pub := ["accumulate", "batched", "chain", "combinations", "combinations_with_replacement", "compress", "count", "cycle", "dropwhile", "filterfalse",
      "groupby", "_grouper", "islice", "pairwise", "permutations", "product", "repeat", "starmap", "takewhile", "_tee", "zip_longest"]
    return pub.map (fun n => (n, iterT n)) ++ [("__doc__", .str "Functional tools for creating and using iterators."),
      ← fnS "itertools" "tee" "iterable, n=, /" fun a => do
        let n ← match a[1]! with | .unbound => pure 2 | v => ssize v
        if n < 0 then valueError "n must be >= 0"
        if n == 0 then return .tuple #[]
        let it ← getIter a[0]!
        let first ← match ← tryAttr it "__copy__" with
          | some _ => pure it
          | none => teeOf it (← mkList #[])
        let mut out := #[first]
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
