/- `list`, `tuple`, `range`, `slice`, `dict`, sets, and the constructors of iterators, `str` and `bytes`. -/
import LeanPython.VM.Mod
import LeanPython.VM.Strings
set_option autoImplicit false

namespace LeanPython.VM.Containers
open LeanPython.AST (BinOp)

/-- Bound of a search, as in `list.index`. -/
def bound (v : Value) (d : Int) : M Int := do
  if v matches .unbound then return d
  match ← index? v with
  | some i => return i
  | none => typeError "slice indices must be integers or have an __index__ method"

/-- `__new__` accepting any arguments, for classes set up by `__init__`. -/
def newAny (t : Value) (f : BaseIO Value) : BaseIO Unit := do
  let cn ← clsName t
  regStatic t "__new__" fun a _ => do
    if a.isEmpty then typeError s!"{cn}.__new__(): not enough arguments"
    if !(a[0]! matches .cls _) then typeError s!"{cn}.__new__(X): X is not a type object ({← typeName a[0]!})"
    if !(← isSubclassRaw a[0]! t) then typeError s!"{cn}.__new__({← clsName a[0]!}): {← clsName a[0]!} is not a subtype of {cn}"
    if let .cls s := a[0]! then
      let m := (← rdCls s).tpNew
      if !(m matches .unbound) then return ← call m a
    wrapAs a[0]! t (← f)

/-- `__init__` with one optional positional argument. -/
def init1 (t : Value) (f : Value → Value → M Unit) : BaseIO Unit := do
  let cn ← clsName t
  reg t "__init__" fun a kw => do
    if !kw.isEmpty then
      if isCls t setT || a[0]?.any (fun v => isCls (typeOf v) t) || a.size == 0 then typeError s!"{cn}() takes no keyword arguments"
      -- a subclass with its own `__new__` may take any
      let base ← lookupMro t "__new__"
      if let some f ← lookupMro (typeOf a[0]!) "__new__" then if let some b := base then if ← b.is f then typeError s!"{cn}() takes no keyword arguments"
    if a.size > 2 then typeError s!"{cn} expected at most 1 argument, got {a.size - 1}"
    f a[0]! (a[1]?.getD .unbound)
    return .none

/-- `range_new`. -/
def rangeNew : Fn := fun a kw => do
  if !kw.isEmpty then typeError "range() takes no keyword arguments"
  let n (i : Nat) : M Int := index a[i]!
  match a.size with
  | 2 => return .range 0 (← n 1) 1
  | 3 => return .range (← n 1) (← n 2) 1
  | 4 =>
    let s ← n 3
    if s == 0 then valueError "range() arg 3 must not be zero"
    return .range (← n 1) (← n 2) s
  | k => typeError s!"range expected at {if k < 2 then "least 1 argument" else "most 3 arguments"}, got {k - 1}"

/-- `enum_new_impl`: the iterator of the argument first, then its own two cells. -/
def enumNew (cls : Value) (a : Array Value) : M Value := do
  let start ← if a[1]! matches .unbound then pure 0 else index a[1]!
  wrapAs cls enumT (← mkIter "enumerate" (.enum (← getIter a[0]!) start (← mkCell #[])))
/-- `enumerate_vectorcall`: the class itself, called, looks at its arguments in its own way, before `f`, its `__new__`. -/
def enumCall (f : Fn) : Fn := fun a kw => do
  let n := a.size - 1
  if n + kw.size > 0 && n + kw.size < 3 && kw.isEmpty || !(a[0]?.any (isCls · enumT)) then return ← f a kw
  if n + kw.size > 2 then typeError (if n == 0 then "enumerate() missing required argument 'iterable'" else s!"enumerate() takes at most 2 arguments ({n + kw.size} given)")
  if n + kw.size == 0 then typeError "enumerate() missing required argument 'iterable'"
  let known := if n == 1 then ["start"] else if kw.size == 1 then ["iterable"] else if kw[0]!.1 == "start" then ["start", "iterable"] else ["iterable", "start"]
  for ((k, _), w) in kw.toList.zip known do if k != w then typeError s!"'{k}' is an invalid keyword argument for enumerate()"
  f a kw

/-- `list.remove`, from the place `i` on. `eqv` is `partial`: what `keyEqFast` answers is asked before it, so that the kernel can follow it (`KernelRemove.lean`). -/
def removeFrom (r : U) (x : Value) (i : Nat) : M Value := do
  match (← rdList r)[i]? with
  | none => valueError "list.remove(x): x not in list"
  | some v =>
    if ← itemIs v x then
      -- `==` may have changed the list: it is what stands at `i` now that goes
      let l ← rdList r
      let n := l.size
      let old := l[i]?.getD .unbound
      (r.ref (Array Value)).modify fun l => if i + 1 == n then l.pop else arrErase l i
      letEnd old
      return .none
    removeFrom r x (i + 1)
partial_fixpoint
where
  @[inline] itemIs (v x : Value) : M Bool := match keyEqFast v x with | some t => pure t | none => eqv v x
def listRemove (l : Value) (a : Array Value) : M Value := do
  match l.prim with
  | .list r => removeFrom r a[0]! 0
  | _ => discard <| lref l; return .none

def initSeqs : BaseIO Unit := do
  newAny listT (mkList #[])
  init1 listT fun l v => do
    let r ← lref l
    -- emptied first, which `v` may see
    if (← r.get).size > 0 then r.set #[]
    match v with
    | .unbound => return
    | .tuple _ | .list _ | .dict _ | .dview .. | .set _ | .fset _ | .range .. =>
      let xs ← toArr v
      -- a list that is being sorted sees no change otherwise
      if xs.size > 0 then r.set xs
    | _ => listExtend r.ref v
  let extend (l v : Value) : M Unit := do
    let .list r := l.prim | return
    if match v with | .obj _ _ (.list q) => q.addr == r.addr | _ => false then
      let xs ← fastArr v
      return ← (r.ref (Array Value)).modify (· ++ xs)
    listExtend r v
  regS listT "append" "object, /" fun l a => do
    listPush (← lref l).ref a[0]!
    return .none
  regS listT "extend" "iterable, /" fun l a => do
    extend l a[0]!
    return .none
  regS listT "__iadd__" "value, /" fun l a => do
    extend l a[0]!
    return l
  regS listT "__imul__" "value, /" fun l a => do
    let some v ← primOp .mult l.prim (.int (← asSsize a[0]!)) | return .notImpl
    let xs ← toArr v
    let r ← lref l
    -- one that is empty already is not touched: `sort` would see it
    if !xs.isEmpty then r.set xs else if (← r.get).size > 0 then letEnd (.tuple (← r.modifyGet fun a => (a, #[])))
    return l
  regS listT "clear" "" fun l _ => do
    let r ← lref l
    -- a list that is being sorted looks empty: `clear` changes nothing then
    if (← r.get).size > 0 then letEnd (.tuple (← r.modifyGet fun a => (a, #[])))
    return .none
  regS listT "copy" "" fun l _ => do mkList (← (← lref l).get)
  regS listT "reverse" "" fun l _ => do (← lref l).modify Array.reverse; return .none
  regS listT "insert" "index, object, /" fun l a => do
    let i ← ssize a[0]!
    let r ← lref l
    let n := (← r.get).size
    let i := if i < 0 then max 0 (i + n) else min i n
    r.modify (arrInsert · i.toNat a[1]!)
    return .none
  regS listT "pop" "index=-1, /" fun l a => do
    let i ← if a[0]! matches .unbound then pure (-1) else ssize a[0]!
    let r ← lref l
    let n := (← r.get).size
    if n == 0 then indexError "pop from empty list"
    let i := if i < 0 then i + n else i
    if i < 0 || i ≥ n then indexError "pop index out of range"
    let v := (← r.get)[i.toNat]!
    r.modify fun l => if i.toNat + 1 == n then l.pop else arrErase l i.toNat
    return v
  regS listT "remove" "value, /" listRemove
  regS listT "sort" "*, key=None, reverse=False" fun l a => do
    let r ← lref l
    let rev ← if a[1]! matches .unbound then pure false else truthy (.int (← cInt a[1]!))
    let xs ← r.get
    if xs.isEmpty then return .none
    -- the list looks empty while it is being sorted
    let mark : Array Value := Array.mkEmpty 1
    r.set mark
    let put (ys : Array Value) : M Bool := do
      -- keys that are finalized now may still change the list
      if ← attending then runPending
      let touched := !(← sameArr (← r.get) mark).1 || mark.size > 0
      r.set ys
      return touched
    let (ys, failed) ← try sortKeyed xs (dUnb a[0]! .none) rev catch e => discard <| put xs; throw e
    let touched ← put ys
    if let some e := failed then throw e
    if touched then valueError "list modified during sort"
    return .none
  regS listT "__reversed__" "" fun l _ => do
    let .list r := l.prim | return .none
    heldIter l (← mkIter "list_reverseiterator" (.revList r (← rdList r).size))
  regS listT "__sizeof__" "" fun l _ => do return .int ((← sizesOf (typeOf l)).1 + 8 * (← (← lref l).get).size : Nat)
  regS tupleT "__sizeof__" "" fun v _ => do
    let .tuple a := v.prim | return .none
    return .int (24 + 8 * a.size : Nat)
  regS tupleT "__getnewargs__" "" fun v _ => return .tuple #[← anew v v.prim]
  regNew tupleT "iterable=(), /" fun cls a => do
    match a[0]! with
    | .unbound => wrapAs cls tupleT (.tuple #[])
    | v@(.tuple _) => wrapAs cls tupleT v
    | _ => wrapAs cls tupleT (.tuple (← toArr a[0]!))
  for t in [listT, tupleT] do
    regS t "index" "value, start=0, stop=9223372036854775807, /" fun l a => do
      let get : M (Array Value) := do match l.prim with | .list r => rdList r | .tuple a => return a | _ => return #[]
      let lo ← bound a[1]! 0
      let hi ← bound a[2]! 0x7FFFFFFFFFFFFFFF
      -- the size is asked after `__index__`, which may change it
      let n := (← get).size
      let clamp (i : Int) : Nat := (max 0 (min (if i < 0 then i + n else i) n)).toNat
      let mut i := clamp lo
      let hi := if hi ≥ 0 then hi.toNat else clamp hi
      while Nat.blt i hi do
        let some x := (← get)[i]? | break
        if ← eqv x a[0]! then return .int i
        i := i + 1
      if isCls t tupleT then valueError "tuple.index(x): x not in tuple"
      valueError s!"{← reprV a[0]!} is not in list"
    regS t "count" "value, /" fun l a => do
      let mut n := 0
      if let .list r := l.prim then
        let mut i := 0
        repeat
          let some j ← listFind r a[0]! i | break
          n := n + 1
          i := j + 1
      else for x in ← toArr l.prim do if ← eqv x a[0]! then n := n + 1
      return .int n
  for t in [listT, tupleT, bytesT, bytearrayT, strT] do
    regS t "__add__" "value, /" fun v a => do
      match ← primOp .add v.prim a[0]!.prim with
      | some r => anew v (← anew a[0]! r)
      | none =>
        if v.prim matches .bytes _ | .bytearray _ then if !(a[0]! matches .str _ | .wide _ | .int _) then if let some x ← bytesPlain? a[0]! then
          if let some r ← addBuffer v a[0]! x then return r
        badOp .add v a[0]! false
    for n in ["__mul__", "__rmul__"] do
      regS t n "value, /" fun v a => do
        anew v ((← primOp .mult v.prim (.int (← asSsize a[0]!))).getD .notImpl)
  -- range
  setFlags rangeT (final := true)
  setFlags sliceT (final := true)
  regStatic rangeT "__new__" rangeNew
  let part (i : Nat) (v : Value) : M Value := match v with
    | .range a b c => return .int (if i == 0 then a else if i == 1 then b else c)
    | .slice a b c => return if i == 0 then a else if i == 1 then b else c
    | _ => return .none
  for t in [rangeT, sliceT] do
    for (n, i) in [("start", 0), ("stop", 1), ("step", 2)] do regGet t n (part i) (member := true)
    let reduce : Array Value → M Value := fun a => return .tuple #[t, .tuple #[← part 0 a[0]!, ← part 1 a[0]!, ← part 2 a[0]!]]
    -- `METH_VARARGS` for a range: it looks at no argument
    if isCls t rangeT then regRaw t "__reduce__" fun a _ => reduce a else regO t "__reduce__" 0 reduce
  let find (v x : Value) : M (Option Int) := do
    let .range a b s := v | return none
    match x with
    | .int _ | .bool _ => if ← contains v x then return some ((intOf x - a).fdiv s) else return none
    | _ =>
      let it ← getIter v
      let mut i := 0
      repeat do
        let some y ← next? it | break
        if ← eqv y x then return some i
        i := i + 1
      let _ := b
      return none
  regS rangeT "index" "value, /" fun v a => do
    match ← find v a[0]! with
    | some i => return .int i
    | none => if a[0]! matches .int _ | .bool _ then valueError s!"{← reprV a[0]!} is not in range" else valueError "sequence.index(x): x not in sequence"
  regS rangeT "count" "value, /" fun v a => do
    if a[0]! matches .int _ | .bool _ then return .int (if ← contains v a[0]! then 1 else 0)
    let mut n := 0
    for x in ← toArr v do if ← eqv x a[0]! then n := n + 1
    return .int n
  regS rangeT "__reversed__" "" fun v _ => do
    let .range a b s := v | return .none
    let n := rangeLen a b s
    let lo := a + s * ((n : Int) - 1)
    mkIter (rangeIterName #[a, b, s, n, a - s]) (.range lo (-s) n)
  regS rangeT "__bool__" "" fun v _ => return .bool (← truthy v)
  -- slice
  regStatic sliceT "__new__" fun a kw => do
    if !kw.isEmpty then typeError "slice() takes no keyword arguments"
    match a.size with
    | 2 => return .slice .none a[1]! .none
    | 3 => return .slice a[1]! a[2]! .none
    | 4 => return .slice a[1]! a[2]! a[3]!
    | k => typeError s!"slice expected at {if k < 2 then "least 1 argument" else "most 3 arguments"}, got {k - 1}"
  regS sliceT "indices" "length, /" fun v a => do
    let .slice x y z := v | return .none
    let n ← index a[0]!
    if n < 0 then valueError "length should not be negative"
    let (s, e, st) ← sliceEnds x y z n.toNat
    return .tuple #[.int s, .int e, .int st]

/-- A view, of class `t`, that is an object by itself and keeps `d`, an instance of a subclass of `dict`, among its attributes. -/
def ownView (k : Nat) (t d : Value) : M Value := do
  let at_ ← newAttrs
  modDict at_ (·.setStr "$of" d)
  return .obj t at_ (.dview (k + 4) (← dref d))

def initDicts : BaseIO Unit := do
  newAny dictT (mkDict .empty)
  let upd (r : U) (a : Array Value) (kw : Kw) (n : String) : M Value := do
    if a.size > 2 then typeError s!"{n} expected at most 1 argument, got {a.size - 1}"
    if let some v := a[1]? then dictUpdate r v
    -- those who watch the dict are told of all of them at once if it is empty: CPython copies the dict of the keywords
    let whole ← if kw.isEmpty then pure false else (·.isSome) <$> dictWatch.get
    let t ← if whole then mkU Dict.empty else pure r
    if ← anyOwn.get then for (k, v) in kw do dictSetR t (← argKey k) v
    else for (k, v) in kw do putStr t k v
    if whole then dictUpdate r (.dict t)
    return .none
  reg dictT "__init__" fun a kw => do upd (← dref a[0]!) a kw "dict"
  reg dictT "update" fun a kw => do upd (← dref a[0]!) a kw "update"
  regSClass dictT "fromkeys" "iterable, value=None, /" fun cls a => do
    let o ← call cls #[]
    let v := dUnb a[1]! .none
    if let .dict r := o then
      match a[0]! with
      | .set q | .fset q =>
        let mut i := 0
        repeat do
          let some (j, e) := (← rdSet q).next? i | break
          dictSetH r e.h e.k v
          i := j
        return o
      | .dict q =>
        discard <| allEntries q false fun e => do dictSetH r e.h e.k v; return true
        return o
      | _ => pure ()
    let it ← getIter a[0]!
    repeat do
      let some k ← next? it | break
      if let .dict r := o then dictSetR r k v else setitem o k v
    return o
  regS dictT "get" "key, default=None, /" fun d a => return (← dictGetR (← dref d) a[0]!).getD (dUnb a[1]! .none)
  regS dictT "setdefault" "key, default=None, /" fun d a => do
    let r ← dref d
    let h ← hashV a[0]!
    if let some i ← Dict.findIn r h a[0]! eqv then return (← rdDict r).valAt i.toUSize
    let v := dUnb a[1]! .none
    modDict r (·.push h a[0]! v)
    return v
  regS dictT "pop" "key, default=, /" fun d a => do
    let r ← dref d
    if (← rdDict r).live == 0 then if !(a[1]! matches .unbound) then return a[1]!
    match ← dictDel r a[0]! with
    | some v => odLost r a[0]!; return v
    | none => if a[1]! matches .unbound then keyError a[0]! else return a[1]!
  regS dictT "popitem" "" fun d _ => do
    let r ← dref d
    match prevEntry (← rdDict r) 0 with
    | some (i, e) =>
      modDict r fun d => d.dropLast (d.size - 1 - i)
      odLost r e.k
      return .tuple #[e.k, e.v]
    | none => keyError (.lit "popitem(): dictionary is empty")
  regS dictT "clear" "" fun d _ => do
    let r ← dref d
    -- nothing changes for those who watch its version
    if (← rdDict r).size > 0 then
      tellDict r .unbound
      if ← orderly then
        let old ← rdDict r
        modDict r fun d => { Dict.empty with slots := d.slots, guard := d.guard, fwd := d.fwd }
        letEnd (.dict (← mkU { old with slots := #[], guard := none, fwd := none }))
      else
        let old := (← rdDict r).entries
        modDict r fun d => { Dict.empty with slots := d.slots, guard := d.guard, fwd := d.fwd }
        release old
    return .none
  regS dictT "copy" "" fun d _ => dictCopy d
  /- A view keeps an instance of a subclass alive, if anything can tell: it has a finalizer or is referred to weakly. -/
  let view (k : Nat) (t d : Value) : M Value := do
    if let .obj _ own p := d then
      let told ← if p matches .owned .. then pure true else (·.guard.isSome) <$> rdDict own
      if told then return ← ownView k t d
    return .dview (if d matches .obj .. then k + 4 else k) (← dref d)
  regS dictT "keys" "" fun d _ => view 0 keysT d
  regS dictT "values" "" fun d _ => view 1 valuesT d
  regS dictT "items" "" fun d _ => view 2 itemsT d
  let isD (v : Value) := v.prim matches .dict _
  -- subclasses that redefine `__iter__` are asked for their keys
  let union (x y : Value) : M Value := do let r ← dictCopy x; dictUpdate (← dref r) y; return r
  regS dictT "__or__" "value, /" fun v a => if isD a[0]! then union v a[0]! else return .notImpl
  regS dictT "__ror__" "value, /" fun v a => if isD a[0]! then union a[0]! v else return .notImpl
  regS dictT "__ior__" "value, /" fun v a => do dictUpdate (← dref v) a[0]!; return v
  -- `__missing__` applies to subclasses
  regS dictT "__getitem__" "key, /" fun v a => do
    match ← dictGetR (← dref v) a[0]! with
    | some v => return v
    | none =>
      if v matches .obj .. then if let some f ← special v "__missing__" then return ← call f #[v, a[0]!]
      keyError a[0]!
  let names := #["dict_reversekeyiterator", "dict_reversevalueiterator", "dict_reverseitemiterator"]
  let rev (k : Nat) (r : U) : M Value := do
    let d ← rdDict r
    if d.slots.size > 0 then return ← odictIter r (k % 4 + 9)
    mkIter names[k % 4]! (.dict (k % 4 + 3) r 0 d.live d.live)
  regS dictT "__reversed__" "" fun d _ => do heldIter d (← rev 0 (← dref d))
  regS dictT "__sizeof__" "" fun d _ => do return .int ((← sizesOf (typeOf d)).1 + (tableSize (← rdDict (← dref d))).1 : Nat)
  for t in [keysT, itemsT] do
    regS t "isdisjoint" "other, /" fun v a => do
      let o := a[0]!
      -- of a set or another view, the longer one is asked about the items of the shorter
      let swap : Bool ← match o.prim with
        | .set _ | .fset _ => pure (decide ((← pyLen o) > (← pyLen v)))
        | .dview k _ => if k % 4 == 1 then pure false else pure (decide ((← pyLen o) > (← pyLen v)))
        | _ => pure false
      let (v, o) := if swap then (o, v) else (v, o)
      let it ← getIter o
      repeat do
        let some x ← next? it | break
        if ← contains v x then return .bool false
      return .bool true
    for op in [BinOp.bitOr, .bitAnd, .sub, .bitXor] do
      let (n, rn, _, _) := opNames op
      let own : Value → Value | .obj _ _ p@(.dview ..) => p | v => v
      regS t n "value, /" fun v a => return (← (← binHook.get) op (own v) (own a[0]!)).getD .notImpl
      regS t rn "value, /" fun v a => return (← (← binHook.get) op (own a[0]!) (own v)).getD .notImpl
  for t in [keysT, valuesT, itemsT] do
    regGet t "mapping" fun v => do
      if let .obj _ at_ _ := v then if let some d := (← rdDict at_).getStr? "$of" then return .mproxy d
      match v with | .dview _ r => return .mproxy (.dict r) | _ => return .none
    regS t "__reversed__" "" fun v _ => do match v.prim with | .dview k r => heldIter v (← rev k r) | _ => return .none

def initSets : BaseIO Unit := do
  newAny setT (newSet PSet.empty)
  let setRef (v : Value) : M (Cell PSet) := return (← sref v).ref PSet
  let addrOf (v : Value) : Option USize := match v.prim with | .set r | .fset r => some r.addr | _ => none
  let same (v x : Value) : Bool := (addrOf v).any fun a => (addrOf x).any (· == a)
  init1 setT fun s v => do
    let c ← setRef s
    let alone := same s v
    c.modify (·.clear)
    if !(v matches .unbound) then setUpdate c v alone
  regNew fsetT "iterable=(), /" fun cls a => do
    match a[0]! with
    | .unbound => wrapAs cls fsetT (.fset (← mkU PSet.empty))
    | v@(.fset _) => if isCls cls fsetT then return v else wrapAs cls fsetT (.fset (← mkU (← toSet v)))
    | _ => wrapAs cls fsetT (.fset (← mkU (← toSet a[0]!)))
  for t in [setT, fsetT] do
    let mk (s : PSet) : M Value := do let r ← mkU { s with guard := none }; return if isCls t fsetT then .fset r else .set r
    let many (n : String) (f : Cell PSet → Array Value → (Value → Bool) → M PSet) : BaseIO Unit := do
      let cn ← clsName t
      reg t n fun a kw => do
        if !kw.isEmpty then typeError s!"{cn}.{n}() takes no keyword arguments"
        let c ← setRef a[0]!
        mk (← if a.size == 1 then do pure (← c.get).copy else f c (a.extract 1 a.size) (same a[0]!))
    many "union" fun s xs same => do
      let c ← mkCell (← s.get).copy
      for x in xs do setUpdate c x (same x)
      c.get
    many "intersection" fun s xs same => do
      let mut s ← setAnd s xs[0]! (same xs[0]!)
      for x in xs.extract 1 xs.size do s ← setAnd (← mkCell s) x
      return s
    many "difference" fun s xs _ => do
      let c ← mkCell (← setSub s xs[0]!)
      for x in xs.extract 1 xs.size do setMinus c x
      c.get
    regS t "symmetric_difference" "other, /" fun v a => do mk (← setXor (← setRef v) a[0]!)
    regS t "issubset" "other, /" fun v a => do
      let s ← sref v
      match a[0]!.prim with
      | .set r | .fset r => return .bool (← onlyIf ((← rdSet s).used ≤ (← rdSet r).used) (subset s r))
      | _ =>
        let n := (← setAnd (s.ref PSet) a[0]!).used
        return .bool (n == (← rdSet s).used)
    regS t "issuperset" "other, /" fun v a => do
      let s ← sref v
      match a[0]!.prim with
      | .set r | .fset r => return .bool (← onlyIf ((← rdSet r).used ≤ (← rdSet s).used) (subset r s))
      | _ =>
        let it ← getIter a[0]!
        repeat do
          let some x ← next? it | break
          if !(← PSet.locateIn (s.ref PSet) (← hashV x) x eqv).1 then return .bool false
        return .bool true
    regS t "isdisjoint" "other, /" fun v a => do
      let s ← setRef v
      if same v a[0]! then return .bool ((← s.get).used == 0)
      match a[0]! with
      | .set r | .fset r =>
        let o := r.ref PSet
        let (s, o) := if (← o.get).used > (← s.get).used then (o, s) else (s, o)
        let mut i := 0
        repeat do
          let some (j, e) := (← o.get).next? i | break
          if (← PSet.locateIn s e.h e.k eqv).1 then return .bool false
          i := j
        return .bool true
      | _ =>
        let it ← getIter a[0]!
        repeat do
          let some x ← next? it | break
          if (← PSet.locateIn s (← hashV x) x eqv).1 then return .bool false
        return .bool true
    regS t "copy" "" fun v _ => do if v matches .fset _ then return v else
      let s ← rdSet (← sref v)
      sizeOk s.tab.size 8
      mk s.copy
    regS t "__reduce__" "" fun v _ => do
      -- a list of what the object itself says that it holds: a subclass may have an order
      let xs ← mkList (← toArr v)
      return .tuple #[← typeOfM v, .tuple #[xs], ← if v matches .obj .. then askState v else pure .none]
    regS t "__sizeof__" "" fun v _ => do let n := (← rdSet (← sref v)).tab.size; return .int ((← sizesOf (typeOf v)).1 + if n ≤ 8 then 0 else 16 * n : Nat)
    for op in [BinOp.bitOr, .bitAnd, .sub, .bitXor] do
      let (n, rn, _, _) := opNames op
      let ok (v : Value) := v.prim matches .set _ | .fset _
      regS t n "value, /" fun v a => do if ok a[0]! then return (← (← binHook.get) op v.prim a[0]!.prim).getD .notImpl else return .notImpl
      regS t rn "value, /" fun v a => do if ok a[0]! then return (← (← binHook.get) op a[0]!.prim v.prim).getD .notImpl else return .notImpl
  regS setT "add" "object, /" fun v a => do
    let h ← hashV a[0]!
    setPut (← setRef v) h a[0]!
    return .none
  let del (v x : Value) : M Bool := do
    let r ← setRef v
    let (found, i) ← setFindIn r x
    if found then
      let old ← if ← orderly then pure ((← r.get).tab[i]?.elim .unbound (·.k)) else pure .unbound
      r.modify (·.eraseAt i)
      letEnd old
    return found
  regS setT "discard" "object, /" fun v a => do discard <| del v a[0]!; return .none
  regS setT "remove" "object, /" fun v a => do if ← del v a[0]! then return .none else keyError a[0]!
  regS setT "pop" "" fun v _ => do
    let r ← setRef v
    let s ← r.get
    if s.used == 0 then keyError (.lit "pop from an empty set")
    let some (i, x) := (nextElem s (s.finger &&& (s.tab.size - 1))).orElse fun _ => nextElem s 0 | return .none
    r.modify fun s => { s.eraseAt i with finger := i + 1 }
    return x
  regS setT "clear" "" fun v _ => do
    let r ← setRef v
    let old ← if ← orderly then pure (← r.get).elems else pure #[]
    r.modify (·.clear)
    releaseVals old
    return .none
  let inplace (n : String) (f : Cell PSet → Array Value → (Value → Bool) → M Unit) : BaseIO Unit := reg setT n fun a kw => do
    if !kw.isEmpty then typeError s!"set.{n}() takes no keyword arguments"
    f (← setRef a[0]!) (a.extract 1 a.size) (same a[0]!)
    return .none
  inplace "update" fun c xs same => for x in xs do setUpdate c x (same x)
  inplace "intersection_update" fun c xs same => do
    let mut s := PSet.empty
    if h : 0 < xs.size then
      s ← setAnd c xs[0] (same xs[0])
      for x in xs.extract 1 xs.size do s ← setAnd (← mkCell s) x
    else s := (← c.get).copy
    let new := s
    c.modify fun old => { new with guard := old.guard, finger := old.finger }
  inplace "difference_update" fun c xs same => for x in xs do setMinus c x (same x)
  regS setT "symmetric_difference_update" "other, /" fun v a => do setXorUpdate (← setRef v) a[0]! (same v a[0]!); return .none
  for (n, op) in [("__ior__", BinOp.bitOr), ("__iand__", .bitAnd), ("__isub__", .sub), ("__ixor__", .bitXor)] do
    regS setT n "value, /" fun v a => do return if ← setInPlace op (← sref v) a[0]! then v else .notImpl

def initIters : BaseIO Unit := do
  regStatic mapT "__new__" fun a kw => do
    if !kw.isEmpty then if !(← otherInit a[0]! mapT) then typeError "map() takes no keyword arguments"
    if a.size < 3 then typeError "map() must have at least two arguments."
    wrapAs a[0]! mapT (← mkIter "map" (.map a[1]! (← (a.extract 2 a.size).mapM getIter)))
  regNew filterT "function, iterable, /" fun cls a => do wrapAs cls filterT (← mkIter "filter" (.filter a[0]! (← getIter a[1]!)))
  regStatic zipT "__new__" fun a kw => do
    let mut strict := false
    namedOnce kw "zip()"
    if kw.size > 1 then typeError s!"zip() takes at most 1 keyword argument ({kw.size} given)"
    for (k, v) in kw do
      if k != "strict" then typeError s!"'{k}' is an invalid keyword argument for zip()"
      strict ← truthy v
    let mut its := #[]
    for x in a.extract 1 a.size do its := its.push (← getIter x)
    wrapAs a[0]! zipT (← mkIter "zip" (.zip its strict (← mkCell #[])))
  for t in [mapT, filterT, zipT, enumT] do regS t "__reduce__" "" fun v _ => do
    let .iter _ r := v.prim | return .none
    let c ← typeOfM v
    match ← (r.ref Iter).get with
    | .map f its => return .tuple #[c, .tuple (#[f] ++ its)]
    | .filter f i => return .tuple #[c, .tuple #[f, i]]
    | .zip its strict _ => return .tuple (#[c, .tuple its] ++ (if strict then #[.bool true] else #[]))
    | .enum i n _ => return .tuple #[c, .tuple #[i, .int n]]
    | _ => return .tuple #[c, .tuple (if isCls t mapT || isCls t filterT then #[.none, .tuple #[]] else if isCls t enumT then #[.tuple #[]] else #[])]
  regS zipT "__setstate__" "state, /" fun v a => do
    let .iter _ r := v.prim | return .none
    if let .zip its _ last ← (r.ref Iter).get then (r.ref Iter).set (.zip its (← truthy a[0]!) last)
    return .none
  regNew enumT "iterable, start=0" enumNew
  -- the class itself, called, looks at its arguments in its own way (`enumerate_vectorcall`)
  let new ← lookupMro enumT "__new__"
  if let some (.bi _ _ r) := new then
    let f := (← rdFn r).fn
    (r.ref NFn).modify ({ · with fn := enumCall f })
  for t in [enumT] do regClass t "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  regNew reversedT "sequence, /" fun cls a => do
    let v := a[0]!
    if let some f ← special v "__reversed__" then
      let v' ← oneMore v
      let r ← call f #[v]
      held v'
      return r
    let no {α : Type} : M α := do typeError s!"'{← typeName v}' object is not reversible"
    if ← isNoneSlot v "__reversed__" then no
    if (v.prim matches .dict _) || (← special v "__getitem__").isNone || (v matches .cls _) then no
    let n ← pyLen v
    let items ← match v with | .tuple _ | .str _ | .wide _ | .bytes _ => some <$> toArr v | _ => pure none
    wrapAs cls reversedT (← mkIter "reversed" (.revSeq v items ((n : Int) - 1)))

def initText : BaseIO Unit := do
  regNew bytesT "source=b'', encoding=, errors=" fun cls a => do
    let v := a[0]!
    if isCls cls bytesT && a[1]! matches .unbound && a[2]! matches .unbound then if v matches .bytes _ then return v
    if a[1]! matches .unbound && a[2]! matches .unbound && v matches .obj .. then
      if let some f ← special v "__bytes__" then
        let v' ← oneMore v
        let r ← call f #[v]
        held v'
        let .bytes _ := r.prim | typeError s!"__bytes__ returned non-bytes (type {← typeName r})"
        if isCls cls bytesT then return r
        return ← wrapAs cls bytesT r.prim
    wrapAs cls bytesT (← anew v (.bytes (← bytesFrom v a[1]! a[2]!)))
  newAny bytearrayT (return .bytearray (← mkU ByteArray.empty))
  let sg := Thunk.mk fun _ => parseSig "source=b'', encoding=, errors="
  reg bytearrayT "__init__" fun a kw => do
    let g ← bindSig "bytearray" "bytearray" sg.get (a.extract 1 a.size) kw
    if let .bytearray r := a[0]!.prim then
      if g[0]! matches .gen .. | .iter .. then if g[1]! matches .unbound then if g[2]! matches .unbound then
        -- the items are added one by one, as the iterator gives them
        noExports r
        (r.ref ByteArray).set .empty
        forEach g[0]! fun x => do
          let n ← index x
          if n < 0 || n > 255 then valueError "byte must be in range(0, 256)"
          noExports r
          (r.ref ByteArray).modify (·.push n.toNat.toUInt8)
          return true
        return .none
      let b ← bytesFrom g[0]! g[1]! g[2]! true
      noExports r
      (r.ref ByteArray).set b
    return .none
  regNew strT "object='', encoding=, errors=" fun cls a => do
    let v := a[0]!
    if v matches .unbound then return ← wrapAs cls strT (.lit "")
    if a[1]! matches .unbound && a[2]! matches .unbound then
      if isCls cls strT then
        if v matches .str _ | .wide _ then return v
        if let .obj .. := v then if let some f ← special v "__str__" then
          let r ← call f #[v]
          if r.prim matches .str _ | .wide _ then return r
          typeError s!"__str__ returned non-string (type {← typeName r})"
      return ← wrapAs cls strT (mkText (← strV v))
    let enc ← strArg (dUnb a[1]! (.lit "utf-8")) "str() argument 'encoding'"
    let errs ← strArg (dUnb a[2]! (.lit "strict")) "str() argument 'errors'"
    if v.prim matches .str _ | .wide _ then typeError "decoding str is not supported"
    match ← bufPlain? v with
    | some m =>
      let s ← decodeB (← m.bytes) enc errs
      Gc.hold m
      wrapAs cls strT (mkText s)
    | none => typeError s!"decoding to str: need a bytes-like object, {← typeName v} found"
  regS strT "__mod__" "value, /" fun v a => do
    let s ← selfS #[v.prim]
    let r ← percent s a[0]! false
    return asGiven v s r true
  regS strT "__rmod__" "value, /" fun v a => do match a[0]!.prim with | .str s | .wide s => return mkText (← percent s v false) | _ => return .notImpl
  regS bytearrayT "__mod__" "value, /" fun v a => return .bytearray (← mkU (unLatin1 (← percent (latin1 (← selfB #[v.prim])) a[0]! true)))
  regS bytearrayT "__rmod__" "value, /" fun v a => do match a[0]!.prim with
    | .bytearray _ => return .bytearray (← mkU (unLatin1 (← percent (latin1 (← selfB #[a[0]!.prim])) v true)))
    | _ => return .notImpl
  regS bytesT "__rmod__" "value, /" fun v a => do match a[0]!.prim with
    | .bytes b => return .bytes (unLatin1 (← percent (latin1 b) v true))
    | _ => return .notImpl
  regS bytesT "__mod__" "value, /" fun v a => return .bytes (unLatin1 (← percent (latin1 (← selfB #[v.prim])) a[0]! true))
  let baReduce (v : Value) (proto : Int) : M Value := do
    let st ← askState v
    let b ← selfB #[v.prim]
    if proto < 3 then
      if b.size == 0 then return .tuple #[typeOf v, .tuple #[], st]
      return .tuple #[typeOf v, .tuple #[mkText (latin1 b), .lit "latin-1"], st]
    return .tuple #[typeOf v, .tuple (if b.size == 0 then #[] else #[.bytes b]), st]
  regS bytearrayT "__reduce__" "" fun v _ => baReduce v 2
  regS bytearrayT "__reduce_ex__" "proto=0, /" fun v a => do baReduce v (← optInt a[0]! 0)
  regS bytesT "__bytes__" "" fun v _ => do anew v (.bytes (← selfB #[v.prim]))
  for t in [bytesT, tupleT] do regS t "__getitem__" "key, /" fun v a => do anew v (← getitem v.prim a[0]!)
  regS strT "__getnewargs__" "" fun v _ => do match v.prim with | .str s | .wide s => return .tuple #[mkText (← newText s)] | x => return .tuple #[x]
  regS bytesT "__getnewargs__" "" fun v _ => do let b ← selfB #[v.prim]; return .tuple #[.bytes (b.extract 0 b.size)]
  regS strT "__sizeof__" "" fun v _ => do
    let some s := v.prim.text? | return .none
    if isAsciiS s then return .int (41 + s.length : Nat)
    let p := points s
    let m := p.foldl max 0
    return .int (if m < 256 then 57 + p.size else if m < 65536 then 58 + 2 * p.size else 60 + 4 * p.size : Nat)
  regS bytesT "__sizeof__" "" fun v _ => do return .int (33 + (← selfB #[v.prim]).size : Nat)
  regS bytearrayT "__sizeof__" "" fun v _ => do return .int ((← sizesOf (typeOf v)).1 + (← Strings.allocOf v) : Nat)

/-- Built-in functions with keyword arguments checked as in CPython. -/
def initFns : BaseIO Unit := do
  let fn (n sig : String) (f : Array Value → M Value) := do modDict builtinsD (·.setStr n (← fnS "builtins" n sig f).2)
  let named (ns : List String) (a : Array Value) : Kw := (ns.toArray.zip a).filter fun (_, v) => !(v matches .unbound)
  fn "round" "number, ndigits=" fun a => pyRound a[0]! (dUnb a[1]! .none)
  fn "compile" "source, filename, mode, flags=, dont_inherit=, optimize=, *, _feature_version=" fun a =>
    pyCompile #[] (named ["source", "filename", "mode", "flags", "dont_inherit", "optimize", "_feature_version"] a)
  fn "__import__" "name, globals=, locals=, fromlist=, level=" fun a =>
    pyImport #[] (named ["name", "globals", "locals", "fromlist", "level"] a)
  fn "sum" "iterable, /, start=" fun a => do
    pySum a[0]! (dUnb a[1]! (.int 0))

initialize
  initFns
  initSeqs
  initDicts
  initSets
  initIters
  initText

end LeanPython.VM.Containers
