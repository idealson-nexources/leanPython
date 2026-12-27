/- `_functools`, `_operator`, `_bisect`, `_heapq`. -/
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

-- ============================================================
-- functools
-- ============================================================

structure Partial where
  fn : Value := .none
  args : Array Value := #[]
  kw : U
instance : Nonempty Partial := ⟨{ kw := Classical.choice inferInstance }⟩

structure LruCache where
  fn : Value
  /-- `none`: unbounded -/
  max : Option Nat
  typed : Bool
  tab : Dict := Dict.empty
  hits : Nat := 0
  misses : Nat := 0
  infoT : Value
instance : Nonempty LruCache := ⟨{ fn := .none, max := none, typed := false, infoT := .none }⟩

initialize partialT : Value ← mkCls "functools" "partial" (dict := true) (weak := true)
initialize lruT : Value ← mkCls "functools" "_lru_cache_wrapper" (dict := true) (weak := true)
initialize keyWrapT : Value ← mkCls "functools" "KeyWrapper" (final := true)
/-- Separates positional from keyword arguments in cache keys. -/
initialize kwdMark : Value ← do mkObj objectT .unbound

/-- The keywords `d` of a `partial`, then `kw`: a value given again takes the place of the first. -/
def mergeKw (d : U) (kw : Kw) : M Kw := do
  let old ← rdDict d
  if old.live == 0 then return kw
  if old.keys.any (!· matches .str _ | .wide _) || (← anyOwn.get) then
    let mut all := old.copy
    for (n, v) in kw do all ← dictSet all (← argKey n) v
    return ← all.items.mapM fun (k, v) => return (← argName k, v)
  let all := old.items.filterMap fun (k, v) => match k with | .str s | .wide s => some (s, (kw.find s).getD v) | _ => none
  return all ++ kw.filter fun (k, _) => !all.any (·.1 == k)

def lruKey (c : LruCache) (args : Array Value) (kw : Kw) : BaseIO Value := do
  if kw.isEmpty && !c.typed && args.size == 1 then
    match args[0]! with
    | .int _ | .str _ | .wide _ => return args[0]!
    | _ => pure ()
  let mut k := args
  if !kw.isEmpty then
    k := k.push kwdMark
    for (n, v) in kw do k := (k.push (← argKey n)).push v
  if c.typed then
    k := k ++ args.map typeOf
    for (_, v) in kw do k := k.push (typeOf v)
  return .tuple k

def lruCall (cell : Cell LruCache) (args : Array Value) (kw : Kw) : M Value := do
  let c ← cell.get
  if c.max == some 0 then
    cell.modify fun c => { c with misses := c.misses + 1 }
    return ← callKw c.fn args kw
  let key ← lruKey c args kw
  let h ← hashV key
  match ← c.tab.find h key eqv with
  | some i =>
    let v := c.tab.valAt i.toUSize
    cell.modify fun c =>
      let c := { c with hits := c.hits + 1 }
      -- the table may have changed while keys were compared
      if c.max.isNone || c.tab.size ≤ i || c.tab.hashAt i.toUSize != h then c
      else if i + 1 == c.tab.size then c
      else
        let tab := c.tab
        let c := { c with tab := Dict.empty }
        { c with tab := (tab.eraseAt i).push h key v }
    return v
  | none =>
    cell.modify fun c => { c with misses := c.misses + 1 }
    let fn := c.fn
    let v ← callKw fn args kw
    let t := (← cell.get).tab
    if (← t.find h key eqv).isNone then
      cell.modify fun c =>
        -- taken out of `c`, which would have it copied
        let tab := c.tab
        let c := { c with tab := Dict.empty }
        let tab := if c.max.any (tab.live ≥ ·) then match nextEntry tab 0 with | some (i, _) => tab.dropFirst i | none => tab else tab
        { c with tab := tab.push h key v }
    return v

def initFunctools : BaseIO Unit := do
  regNoNew [keyWrapT]
  regStatic partialT "__new__" fun a kw => do
    if a.size < 2 then typeError "type 'partial' takes at least one argument"
    let f := a[1]!
    let mut args := a.extract 2 a.size
    let mut fn := f
    let mut kw := kw
    if let .obj c d (.opq u) := f then
      if ← isSubclassRaw c partialT then
        -- nested partials are flattened unless they carry attributes
        if (← rdDict d).live == 0 then
          let p ← (u.ref Partial).get
          fn := p.fn
          args := p.args ++ args
          kw ← mergeKw p.kw kw
    if !(← isCallable fn) then typeError "the first argument must be callable"
    mkInst a[0]! ({ fn, args, kw := ← mkU (← dictOfKw kw) } : Partial)
  let pd (v : Value) : M Partial := do (← payload Partial v).get
  reg partialT "__call__" fun a kw => do
    let p ← pd a[0]!
    callNamed p.fn (p.args ++ a.extract 1 a.size) (← mergeKw p.kw kw)
  regGet partialT "func" (fun v => return (← pd v).fn) none true
  regGet partialT "args" (fun v => return .tuple (← pd v).args) none true
  regGet partialT "keywords" (fun v => return .dict (← pd v).kw) none true
  regGet partialT "__dict__" instDict (some setOwnDict)
  regGet lruT "__dict__" instDict (some setOwnDict)
  regS partialT "__repr__" "" fun v _ => do
    let s ← withReprGuard v "..." do
      let p ← pd v
      let c := typeOf v
      let n ← if isCls c partialT then pure "functools.partial" else clsName c
      let mut out := s!"{n}({← reprV p.fn}"
      for x in p.args do out := out ++ ", " ++ (← reprV x)
      for (k, x) in (← rdDict p.kw).items do out := out ++ s!", {← strV k}={← reprV x}"
      return out ++ ")"
    return mkText s
  regS partialT "__reduce__" "" fun v _ => do
    let p ← pd v
    let d ← match ← dictOf? v with | some d => if (← rdDict d).live > 0 then instDict v else pure .none | none => pure .none
    return .tuple #[typeOf v, .tuple #[p.fn], .tuple #[p.fn, .tuple p.args, .dict p.kw, d]]
  regS partialT "__setstate__" "state, /" fun v a => do
    let bad {α : Type} : M α := typeError "invalid partial state"
    let .tuple #[f, args, kw, d] := a[0]!.prim | bad
    if !(← isCallable f) then bad
    let .tuple args := args.prim | bad
    let kw ← match kw.prim with | .dict r => if kw matches .dict _ then pure r else mkU (← rdDict r).copy | .none => mkU Dict.empty | _ => bad
    (← payload Partial v).set { fn := f, args, kw }
    if let .obj _ o _ := v then
      match d.prim with
      | .dict r => let n ← rdDict r; modDict o fun x => { n with slots := x.slots, guard := x.guard, fwd := none }
      | _ => modDict o fun x => { Dict.empty with slots := x.slots, guard := x.guard }
    return .none
  for t in [partialT] do regClass t "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  -- cmp_to_key objects: comparison function, wrapped object
  regGet keyWrapT "obj" (fun v => do
    match ← (← payload (Array Value) v).get with
    | #[_, x] => return x
    | _ => attrError "object") (some fun v x => do (← payload (Array Value) v).modify fun a => #[a[0]!, x]) true
  regS keyWrapT "__call__" "obj" fun v a => do mkInst keyWrapT #[(← (← payload (Array Value) v).get)[0]!, a[0]!]
  for (n, op) in cmpOps do
    regS keyWrapT n "other, /" fun v a => do
      if !isCls (typeOf a[0]!) keyWrapT then typeError "other argument must be K instance"
      let x ← (← payload (Array Value) v).get
      let y ← (← payload (Array Value) a[0]!).get
      if x.size < 2 || y.size < 2 then attrError "object"
      compareOp op (← call x[0]! #[x[1]!, y[1]!]) (.int 0)
  regV keyWrapT "__hash__" .none
  -- lru_cache
  let ld (v : Value) : M (Cell LruCache) := payload LruCache v
  regNew lruT "user_function, maxsize, typed, cache_info_type" fun c a => do
    if !(← isCallable a[0]!) then typeError "the first argument must be callable"
    let max ← match a[1]! with
      | .none => pure none
      | v => match ← index? v with
        | some n => pure (some n.toNat)
        | none => typeError "maxsize should be integer or None"
    let o ← mkInst c ({ fn := a[0]!, max, typed := ← truthy a[2]!, infoT := a[3]! } : LruCache)
    if let some (.dict d) ← tryAttr a[0]! "__dict__" then
      let d ← rdDict d
      if d.size != 0 then if let .obj _ od _ := o then modDict od fun x => { d with slots := x.slots, guard := x.guard, fwd := none }
    return o
  reg lruT "__call__" fun a kw => do lruCall (← ld a[0]!) (a.extract 1 a.size) kw
  if let .cls r := lruT then lruClass.set r.addr
  lruHook.set fun u a => lruCall (u.ref LruCache) a #[]
  regS lruT "cache_info" "" fun v _ => do
    let c ← (← ld v).get
    call c.infoT #[.int c.hits, .int c.misses, (c.max.map fun n => Value.int n).getD .none, .int c.tab.live]
  regS lruT "cache_clear" "" fun v _ => do (← ld v).modify ({ · with tab := Dict.empty, hits := 0, misses := 0 }); return .none
  regS lruT "__reduce__" "" fun v _ => getattr v "__qualname__"
  regRaw lruT "__copy__" fun a _ => return a[0]!
  regRaw lruT "__deepcopy__" fun a _ => return a[0]!
  regS lruT "__get__" "instance, owner=, /" fun v a => return if a[0]! matches .none then v else .meth a[0]! v
  defMod "_functools" do
    return [("__doc__", .lit "Tools that operate on functions."), ("partial", partialT), ("_lru_cache_wrapper", lruT),
      ← fnS "_functools" "cmp_to_key" "mycmp" fun a => mkInst keyWrapT #[a[0]!],
      ← fnS "_functools" "reduce" "function, iterable, initial=, /" fun a => do
        let it ← match ← (try iterOpt a[1]! catch e => if ← isExc e "TypeError" then pure none else throw e) with
          | some it => pure it
          | none => typeError "reduce() arg 2 must support iteration"
        let mut acc := a[2]!
        repeat
          let some x ← next? it | break
          if acc matches .unbound then acc := x else acc ← call a[0]! #[acc, x]
        if acc matches .unbound then typeError "reduce() of empty iterable with no initial value"
        return acc]

-- ============================================================
-- operator
-- ============================================================

initialize itemgetterT : Value ← mkCls "operator" "itemgetter"
initialize attrgetterT : Value ← mkCls "operator" "attrgetter"
initialize methodcallerT : Value ← mkCls "operator" "methodcaller"

def seqIndex (a b : Value) (count : Bool) : M Value := do
  let mut n := 0
  let mut i := 0
  let it ← match ← (try iterOpt a catch e => if ← isExc e "TypeError" then pure none else throw e) with
    | some it => pure it
    | none => typeError s!"argument of type '{← typeName a}' is not iterable"
  repeat
    let some x ← next? it | break
    if ← if (← x.is b) then pure true else eqv x b then
      if !count then return .int i
      n := n + 1
    i := i + 1
  if count then return .int n
  valueError "sequence.index(x): x not in sequence"

/-- Constant-time comparison (the time does not matter here, the checks do). -/
def compareDigest (a b : Value) : M Value := do
  match a.prim, b.prim with
  | .str x, .str y | .wide x, .str y | .str x, .wide y | .wide x, .wide y =>
    if !isAsciiS x || !isAsciiS y then typeError "comparing strings with non-ASCII characters is not supported"
    return .bool (x == y)
  | x, y => match ← bytesOf? x, ← bytesOf? y with
    | some x, some y => return .bool (x == y)
    | _, _ => typeError s!"unsupported operand types(s) or combination of types: '{← typeName a}' and '{← typeName b}'"

-- inline: an operation then borrows its operands from the array of arguments, and a special method finds no other reference to them
@[inline] private def two (n : String) (f : Value → Value → M Value) : BaseIO (String × Value) := fnS "_operator" n "a, b, /" fun a => f a[0]! a[1]!
@[inline] private def one (n : String) (f : Value → M Value) : BaseIO (String × Value) := fnS "_operator" n "a, /" fun a => f a[0]!

/-- The call of an `itemgetter`, an `attrgetter` or a `methodcaller`: one object. -/
private def getterCall (t : Value) (name : String) (f : Value → Value → M Value) : BaseIO Unit :=
  reg t "__call__" fun a kw => do
    if !kw.isEmpty then typeError s!"{name}() takes no keyword arguments"
    if a.size != 2 then typeError s!"{name} expected 1 argument, got {a.size - 1}"
    let v := a[0]!
    holding v (f v a[1]!)

def initOperator : BaseIO Unit := do
  let items (v : Value) : M (Array Value) := do (← payload (Array Value) v).get
  regNew itemgetterT "item=, /" fun _ _ => typeError "itemgetter expected 1 argument, got 0"
  regStatic itemgetterT "__new__" fun a kw => do
    if !kw.isEmpty then typeError "itemgetter() takes no keyword arguments"
    if a.size < 2 then typeError "itemgetter expected 1 argument, got 0"
    mkInst a[0]! (a.extract 1 a.size)
  getterCall itemgetterT "itemgetter" fun v a => do
    match ← items v with
    | #[i] => getitem a i
    | is => return .tuple (← is.mapM (getitem a ·))
  regS itemgetterT "__repr__" "" fun v _ => do
    return mkText s!"{← qualName (typeOf v)}({", ".intercalate (← (← items v).toList.mapM reprV)})"
  regS itemgetterT "__reduce__" "" fun v _ => do return .tuple #[typeOf v, .tuple (← items v)]
  regStatic attrgetterT "__new__" fun a kw => do
    if !kw.isEmpty then typeError "attrgetter() takes no keyword arguments"
    if a.size < 2 then typeError "attrgetter expected 1 argument, got 0"
    for x in a.extract 1 a.size do if !(x.prim matches .str _ | .wide _) then typeError "attribute name must be a string"
    mkInst a[0]! (a.extract 1 a.size)
  getterCall attrgetterT "attrgetter" fun v a => do
    let one (n : Value) : M Value := do
      let n ← strArg n "name"
      if !hasChar n '.' then getattr a n else n.splitOn "." |>.foldlM (fun o (n : String) => getattr o n) a
    match ← items v with
    | #[n] => one n
    | ns => return .tuple (← ns.mapM one)
  regS attrgetterT "__repr__" "" fun v _ => do
    return mkText s!"{← qualName (typeOf v)}({", ".intercalate (← (← items v).toList.mapM reprV)})"
  regS attrgetterT "__reduce__" "" fun v _ => do return .tuple #[typeOf v, .tuple (← items v)]
  -- name, positional arguments, keywords
  regStatic methodcallerT "__new__" fun a kw => do
    if a.size < 2 then typeError "methodcaller needs at least one argument, the method name"
    if !(a[1]!.prim matches .str _ | .wide _) then typeError "method name must be a string"
    mkInst a[0]! #[a[1]!, .tuple (a.extract 2 a.size), .dict (← mkU (← dictOfKw kw))]
  let kws (v : Value) : M Kw := do match v with | .dict d => mergeKw d #[] | _ => return #[]
  let args (v : Value) : Array Value := match v with | .tuple a => a | _ => #[]
  getterCall methodcallerT "methodcaller" fun v a => do
    let i ← items v
    callMeth a (← strArg i[0]! "name") (args i[1]!) (← kws i[2]!)
  regS methodcallerT "__repr__" "" fun v _ => do
    let i ← items v
    let mut out := [← reprV i[0]!] ++ (← (args i[1]!).toList.mapM reprV)
    for (k, x) in ← kws i[2]! do out := out ++ [s!"{k}={← reprV x}"]
    return mkText s!"{← qualName (typeOf v)}({", ".intercalate out})"
  regS methodcallerT "__reduce__" "" fun v _ => do
    let i ← items v
    let k ← kws i[2]!
    if k.isEmpty then return .tuple #[typeOf v, .tuple (#[i[0]!] ++ args i[1]!)]
    let p ← callKw partialT #[typeOf v, i[0]!] k
    return .tuple #[p, i[1]!]
  for t in [itemgetterT, attrgetterT, methodcallerT] do regV t "__module__" (.lit "operator")
  defMod "_operator" do
    let mut out := [("itemgetter", itemgetterT), ("attrgetter", attrgetterT), ("methodcaller", methodcallerT)]
    for (n, op) in [("add", BinOp.add), ("sub", .sub), ("mul", .mult), ("matmul", .matMult), ("truediv", .div), ("floordiv", .floorDiv), ("mod", .mod),
        ("pow", .pow), ("lshift", .lShift), ("rshift", .rShift), ("and_", .bitAnd), ("or_", .bitOr), ("xor", .bitXor)] do
      out := out ++ [← two n (fun a b => binop op a b)]
      let i := "i" ++ (if n.endsWith "_" then (n.dropEnd 1).toString else n)
      out := out ++ [← two i (augment op)]
    for (n, op) in [("eq", CmpOp.eq), ("ne", .notEq), ("lt", .lt), ("le", .ltE), ("gt", .gt), ("ge", .gtE)] do out := out ++ [← two n (compareOp op)]
    return out ++ [
      ← one "neg" (unop .uSub), ← one "pos" (unop .uAdd), ← one "invert" (unop .invert), ← one "inv" (unop .invert), ← one "not_" fun v => return .bool !(← truthy v),
      ← one "truth" fun v => return .bool (← truthy v), ← one "abs" fun v => do call (← getattr (.module builtinsD) "abs") #[v],
      ← one "index" fun v => do if v matches .int _ then return v else return .int (← index v),
      ← two "is_" fun a b => return .bool ((← a.is b)), ← two "is_not" fun a b => return .bool !((← a.is b)),
      ← two "getitem" getitem, ← fnS "_operator" "setitem" "a, b, c, /" fun a => do setitem a[0]! a[1]! a[2]!; return .none,
      ← two "delitem" fun a b => do delitem a b; return .none,
      ← two "contains" fun a b => return .bool (← contains a b),
      ← two "countOf" fun a b => seqIndex a b true, ← two "indexOf" fun a b => seqIndex a b false,
      ← two "concat" (seqConcat false), ← two "iconcat" (seqConcat true),
      ← fnS "_operator" "length_hint" "obj, default=, /" fun a => do
        if !((dUnb a[1]! (.int 0)).prim matches .int _ | .bool _) then typeError s!"'{← typeName a[1]!}' object cannot be interpreted as an integer"
        return .int (← lengthHint a[0]! (← index (dUnb a[1]! (.int 0)))),
      ← two "_compare_digest" compareDigest,
      ("call", .bi "call" 0 (← mkU ({ owner := .lit "_operator", fn := fun a kw => do
        if a.isEmpty then typeError "call expected at least 1 argument, got 0"
        callKw a[0]! (a.extract 1 a.size) kw } : NFn)))]

-- ============================================================
-- bisect, heapq
-- ============================================================

def initBisect : BaseIO Unit := do
  let sig := "a, x, lo=, hi=, *, key="
  let find (right : Bool) (a : Array Value) : M Nat := do
    let lo ← match a[2]! with | .unbound => pure 0 | v => ssize v
    if lo < 0 then valueError "lo must be non-negative"
    let mut lo := lo.toNat
    let mut hi ← match a[3]! with | .unbound | .none => pyLen a[0]! | v => do pure (← ssize v).toNat
    match a[0]! with
    | .list _ | .tuple _ | .str _ | .wide _ => pure ()
    | s =>
      let map ← match s with | .dict _ => pure true | .obj c _ (.dict _) => sameAsDict c "__getitem__" | _ => pure false
      if map then typeError s!"{← typeName s} is not a sequence"
      if (← special s "__getitem__").isNone then typeError s!"'{← typeName s}' object does not support indexing"
    let key := dUnb a[4]! .none
    let x := a[1]!
    while lo < hi do
      let mid := (lo + hi) / 2
      let y ← getitem a[0]! (.int mid)
      let y ← if key matches .none then pure y else call key #[y]
      if right then
        if ← truthy (← compareOp .lt x y) then hi := mid else lo := mid + 1
      else if ← truthy (← compareOp .lt y x) then lo := mid + 1 else hi := mid
    return lo
  let ins (right : Bool) (a : Array Value) : M Value := do
    let key := dUnb a[4]! .none
    let i ← if key matches .none then find right a else do find right (a.set! 1 (← call key #[a[1]!]))
    match a[0]! with
    | .list r => (r.ref (Array Value)).modify fun l => arrInsert l (min i l.size) a[1]!
    | l => discard <| callMeth l "insert" #[.int i, a[1]!]
    return .none
  defMod "_bisect" do
    return [← fnS "_bisect" "bisect_right" sig fun a => return .int (← find true a), ← fnS "_bisect" "bisect_left" sig fun a => return .int (← find false a),
      ← fnS "_bisect" "insort_right" sig (ins true), ← fnS "_bisect" "insort_left" sig (ins false)]

/-- Heap algorithms of `heapq`, on the list itself; `lt` may run user code that changes it. -/
partial def siftDown (l : Cell (Array Value)) (lt : Value → Value → M Bool) (start pos : Nat) : M Unit := do
  if pos > start then
    let parent := (pos - 1) / 2
    let a ← l.get
    let n := a.size
    let x ← readAt a pos
    let p ← readAt a parent
    let less ← lt x p
    if (← l.get).size != n then raise "RuntimeError" "list changed size during iteration"
    if less then
      -- what stands there now: `lt` may have put other items
      l.modify (·.swapIfInBounds pos parent)
      siftDown l lt start parent
partial def siftUp (l : Cell (Array Value)) (lt : Value → Value → M Bool) (pos0 : Nat) : M Unit := do
  let n := (← l.get).size
  let mut pos := pos0
  while 2 * pos + 1 < n do
    let mut c := 2 * pos + 1
    if c + 1 < n then
      let a ← l.get
      let x ← readAt a c
      let y ← readAt a (c + 1)
      if !(← lt x y) then c := c + 1
      if (← l.get).size != n then raise "RuntimeError" "list changed size during iteration"
    let k := c
    let q := pos
    l.modify (·.swapIfInBounds q k)
    pos := c
  siftDown l lt pos0 pos

def initHeapq : BaseIO Unit := do
  let lt (a b : Value) : M Bool := do match a, b with
    | .int x, .int y => return x < y
    | .float x, .float y => return x < y
    | .text x, .text y => return x.lt y  -- one form: the other goes the general way
    | .tuple x, .tuple y => seqCmp .lt x y
    | _, _ => truthy (← compareOp .lt a b)
  let gt (a b : Value) : M Bool := lt b a
  let lref (fn : String) (v : Value) : M (Cell (Array Value)) := do
    match v.prim with | .list r => discard <| rdList r; return r.ref (Array Value) | _ => typeError s!"{fn}() argument{if fn == "heapify" || fn == "heappop" || fn.startsWith "_" && !fn.startsWith "_heapr" then "" else " 1"} must be list, not {← typeName v}"
  let heapify (lt : Value → Value → M Bool) (l : Cell (Array Value)) : M Value := do
    let n := (← l.get).size
    for i in [0:n / 2] do siftUp l lt (n / 2 - 1 - i)
    return .none
  let pop (lt : Value → Value → M Bool) (l : Cell (Array Value)) : M Value := do
    let a ← l.get
    if a.isEmpty then indexError "index out of range"
    let last ← readAt a (a.size - 1)
    let top ← readAt a 0
    -- the array is not kept, to be changed in place
    let one := a.size == 1
    l.modify (·.pop)
    if one then return last
    l.modify (·.set! 0 last)
    siftUp l lt 0
    return top
  let replace (lt : Value → Value → M Bool) (l : Cell (Array Value)) (x : Value) : M Value := do
    let a ← l.get
    if a.isEmpty then indexError "index out of range"
    let top ← readAt a 0
    l.modify (·.set! 0 x)
    siftUp l lt 0
    return top
  defMod "_heapq" do
    let f (n sig : String) (g : Cell (Array Value) → Array Value → M Value) := fnS "_heapq" n sig fun a => do g (← lref n a[0]!) a
    return [
      ← f "heappush" "heap, item, /" fun l a => do l.modify (·.push a[1]!); siftDown l lt 0 ((← l.get).size - 1); return .none,
      ← f "heappop" "heap, /" fun l _ => pop lt l,
      ← f "heapify" "heap, /" fun l _ => heapify lt l,
      ← f "heapreplace" "heap, item, /" fun l a => replace lt l a[1]!,
      ← f "heappushpop" "heap, item, /" fun l a => do
        match (← l.get)[0]? with
        | none => return a[1]!
        | some t => if ← lt t a[1]! then
            if (← l.get).isEmpty then indexError "index out of range"
            replace lt l a[1]! else return a[1]!,
      ← f "_heappop_max" "heap, /" fun l _ => pop gt l,
      ← f "_heapify_max" "heap, /" fun l _ => heapify gt l,
      ← f "_heapreplace_max" "heap, item, /" fun l a => replace gt l a[1]!]

initialize initFunctools
initialize initOperator
initialize initBisect
initialize initHeapq

end LeanPython.VM
