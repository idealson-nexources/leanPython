/- `_collections`: deque, defaultdict, OrderedDict and helpers. -/
import LeanPython.VM.Containers
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

/-- Double-ended queue: `front` holds the first items in reverse order. -/
structure Deque where
  front : Array Value := #[]
  back : Array Value := #[]
  max : Option Nat := none
  /-- Changes with every modification, to detect it during iteration. -/
  ver : Nat := 0
instance : Inhabited Deque := ⟨{}⟩

/-- Add 1 to the count of `k`. -/
def bump (r : U) (k : Value) : M Bool := do
  let h ← hashV k
  match ← (← rdDict r).find h k eqv with
  | some i => match ← readAt (← rdDict r).entries i with
    | { v := .int n, .. } => modDict r (·.setAt i (.int (n + 1)))
    -- adding may run a program, which may change the dict
    | e => dictSetH r h k (← binop .add e.v (.int 1))
  | none => dictRoom r; modDict r (·.push h k (.int 1))
  return true

namespace Deque
@[inline] def size (d : Deque) : Nat := d.front.size + d.back.size
def toArray (d : Deque) : Array Value := if d.front.isEmpty then d.back else d.front.reverse ++ d.back
def get! (d : Deque) (i : Nat) : Value := if i < d.front.size then d.front[d.front.size - 1 - i]! else d.back[i - d.front.size]!
def set! (d : Deque) (i : Nat) (v : Value) : Deque :=
  let ⟨f, b, m, ver⟩ := d
  if i < f.size then let k := f.size - 1 - i; ⟨f.set! k v, b, m, ver⟩ else let k := i - f.size; ⟨f, b.set! k v, m, ver⟩
def ofArray (d : Deque) (a : Array Value) : Deque := { d with front := #[], back := a, ver := d.ver + 1 }
def popFront (d : Deque) : Option Value × Deque :=
  let ⟨f, b, m, ver⟩ := d
  if f.isEmpty then
    if b.isEmpty then (none, ⟨f, b, m, ver⟩) else
    -- move half of the items over
    let k := (b.size + 1) / 2
    let nf := (b.extract 0 k).reverse
    (nf.back?, ⟨nf.pop, b.extract k b.size, m, ver + 1⟩)
  else (f.back?, ⟨f.pop, b, m, ver + 1⟩)
def popBack (d : Deque) : Option Value × Deque :=
  let ⟨f, b, m, ver⟩ := d
  if b.isEmpty then
    if f.isEmpty then (none, ⟨f, b, m, ver⟩) else
    let k := (f.size + 1) / 2
    let nb := (f.extract 0 k).reverse
    (nb.back?, ⟨f.extract k f.size, nb.pop, m, ver + 1⟩)
  else (b.back?, ⟨f, b.pop, m, ver + 1⟩)
def pushBack (d : Deque) (v : Value) : Deque :=
  let ⟨f, b, m, ver⟩ := d
  let d : Deque := ⟨f, b.push v, m, ver + 1⟩
  if d.max.any (d.size > ·) then d.popFront.2 else d
def pushFront (d : Deque) (v : Value) : Deque :=
  let ⟨f, b, m, ver⟩ := d
  let d : Deque := ⟨f.push v, b, m, ver + 1⟩
  if d.max.any (d.size > ·) then d.popBack.2 else d
/-- `_deque_rotate`: to the right. -/
def rotate (d : Deque) (n : Int) : Deque := Id.run do
  if d.size ≤ 1 then return d
  let k := (n % d.size).toNat
  let mut d := { d with ver := d.ver + 1 }
  if k ≤ d.size / 2 then
    for _ in [0:k] do
      let (x, e) := d.popBack
      let ⟨f, b, m, ver⟩ := e
      d := ⟨f.push (x.getD .none), b, m, ver⟩
  else
    for _ in [0:d.size - k] do
      let (x, e) := d.popFront
      let ⟨f, b, m, ver⟩ := e
      d := ⟨f, b.push (x.getD .none), m, ver⟩
  return d
end Deque

initialize dequeT : Value ← mkCls "collections" "deque" (weak := true)
initialize defaultdictT : Value ← mkCls "collections" "defaultdict" dictT (weak := false)
initialize odictT : Value ← mkCls "collections" "OrderedDict" dictT (dict := true) (weak := true)
initialize tupleGetterT : Value ← mkCls "collections" "_tuplegetter"

def dequeIter (kind : String) (v : Value) (rev : Bool) (start : Nat := 0) : M Value := do
  let c ← payload Deque v
  let d ← c.get
  let st ← mkCell #[v, Value.int start]
  let ver := d.ver
  let step : M (Option Value) := do
    let #[_, .int i] ← st.get | return none
    let d ← c.get
    let i := i.toNat
    if d.ver != ver then st.set #[]; raise "RuntimeError" "deque mutated during iteration"
    if i ≥ d.size then return none
    st.set #[v, .int (i + 1)]
    return some (d.get! (if rev then d.size - 1 - i else i))
  mkIter kind (.fn step st)

def initDeque : BaseIO Unit := do
  if let .cls r := dequeT then modCls r ({ · with seqMap := 1 })
  let dq (v : Value) : M (Cell Deque) := payload Deque v
  let isDq (v : Value) : BaseIO Bool := isSubclassRaw (typeOf v) dequeT
  let changed {α : Type} : M α := raise "RuntimeError" "deque mutated during iteration"
  let room (c : Cell Deque) : M Unit := do let d ← c.get; arrayRoom d.back; arrayRoom d.front
  let extend (c : Cell Deque) (it : Value) (left : Bool) : M Unit := do
    -- the queue itself is copied first
    let it ← match it with
      | .obj _ _ (.opq u) => if (← isDq it) && u.addr == c.ref.addr then Value.tuple <$> toArr it else pure it
      | _ => pure it
    forEach it fun x => do room c; c.modify (if left then (·.pushFront x) else (·.pushBack x)); return true
  regStatic dequeT "__new__" fun a _ => do mkInst a[0]! ({} : Deque)
  let sg := parseSig "iterable=, maxlen="
  reg dequeT "__init__" fun a kw => do
    let b ← bindSig "deque" "deque" sg (a.extract 1 a.size) kw
    let c ← dq a[0]!
    let max ← match b[1]! with
      | .unbound | .none => pure none
      | v => match v.prim with
        | .int _ | .bool _ => do
          let n ← ssize v
          if n < 0 then valueError "maxlen must be non-negative" else pure (some n.toNat)
        | _ => typeError "an integer is required"
    c.modify fun d => { d with front := #[], back := #[], max, ver := d.ver + 1 }
    if !(b[0]! matches .unbound) then extend c b[0]! false
    return .none
  regS dequeT "append" "item, /" fun v a => do let c ← dq v; room c; c.modify (·.pushBack a[0]!); return .none
  regS dequeT "appendleft" "item, /" fun v a => do let c ← dq v; room c; c.modify (·.pushFront a[0]!); return .none
  regS dequeT "pop" "" fun v _ => do
    match ← (← dq v).modifyGet (·.popBack) with | some x => return x | none => indexError "pop from an empty deque"
  regS dequeT "popleft" "" fun v _ => do
    match ← (← dq v).modifyGet (·.popFront) with | some x => return x | none => indexError "pop from an empty deque"
  regS dequeT "extend" "iterable, /" fun v a => do extend (← dq v) a[0]! false; return .none
  regS dequeT "extendleft" "iterable, /" fun v a => do extend (← dq v) a[0]! true; return .none
  regS dequeT "clear" "" fun v _ => do (← dq v).modify (·.ofArray #[]); return .none
  regS dequeT "rotate" "n=, /" fun v a => do
    let n ← match a[0]! with | .unbound => pure 1 | x => ssize x
    (← dq v).modify (·.rotate n)
    return .none
  regS dequeT "reverse" "" fun v _ => do (← dq v).modify fun d => { d with front := d.back, back := d.front }; return .none
  let copy (v : Value) : M Value := do
    let d ← (← dq v).get
    if isCls (typeOf v) dequeT then return ← mkInst dequeT { d with ver := 0 }
    let r ← call (typeOf v) (if d.max.isNone then #[v] else #[v, .int (d.max.getD 0)])
    if !(← isDq r) then typeError s!"{← typeName v}() must return a deque, not {← typeName r}"
    return r
  for n in ["copy", "__copy__"] do regS dequeT n "" fun v _ => copy v
  -- position of an item between two bounds, in a queue that had the state `ver` when the call began
  let findIn (c : Cell Deque) (x : Value) (lo hi ver : Nat) : M (Option Nat) := do
    let mut d ← c.get
    for i in [lo:hi] do
      let y := d.get! i
      match seenEq y x with
      | some true => return some i
      | some false => if d.ver != ver then changed
      | none =>
        if ← if y.is x then pure true else eqv y x then return some i
        d ← c.get
        if d.ver != ver then changed
    return none
  regS dequeT "count" "x, /" fun v a => do
    let c ← dq v
    let mut d ← c.get
    let ver := d.ver
    let mut n := 0
    for i in [0:d.size] do
      let y := d.get! i
      match seenEq y a[0]! with
      | some same => if same then n := n + 1
      | none =>
        let same ← if y.is a[0]! then pure true else eqv y a[0]!
        d ← c.get
        if d.ver != ver then changed
        if same then n := n + 1
    return .int n
  regS dequeT "index" "x, start=, stop=, /" fun v a => do
    let c ← dq v
    let d ← c.get
    let bound (x : Value) (d : Int) : M Int := do match x with
      | .unbound => pure d
      | x => match ← index? x with
        | some i => pure i
        | none => typeError "slice indices must be integers or have an __index__ method"
    let lo ← bound a[1]! 0
    let hi ← bound a[2]! d.size
    let n := (← c.get).size
    let clampI (i : Int) : Nat := min n (if i < 0 then max 0 (i + n) else i).toNat
    match ← findIn c a[0]! (clampI lo) (clampI hi) d.ver with
    | some i => return .int i
    | none => valueError s!"{← reprV a[0]!} is not in deque"
  regS dequeT "__contains__" "x, /" fun v a => do
    let c ← dq v
    let d ← c.get
    return .bool (← findIn c a[0]! 0 d.size d.ver).isSome
  regS dequeT "remove" "x, /" fun v a => do
    let c ← dq v
    let d ← c.get
    let (n, ver) := (d.size, d.ver)
    for i in [0:n] do
      let y := (← c.get).get! i
      let same ← if y.is a[0]! then pure true else eqv y a[0]!
      if (← c.get).ver != ver then indexError "deque mutated during iteration"
      if same then c.modify fun d => d.ofArray (arrErase d.toArray i); return .none
    valueError s!"{← reprV a[0]!} is not in deque"
  regS dequeT "insert" "i, x, /" fun v a => do
    let c ← dq v
    let n : Int := (← c.get).size
    let i ← ssize a[0]!
    let d ← c.get
    if d.max.any (d.size ≥ ·) then indexError "deque already at its maximum size"
    c.modify fun d =>
      if i ≥ n then d.pushBack a[1]! else if i ≤ -n || i == 0 then d.pushFront a[1]! else
      let d := d.rotate (-i)
      (if i < 0 then d.pushBack a[1]! else d.pushFront a[1]!).rotate i
    return .none
  -- the size counts as it is after the `__index__` of the argument
  let idx (c : Cell Deque) (v : Value) : M Nat := do
    let some i ← index? v | typeError s!"sequence index must be integer, not '{← typeName v}'"
    if i > 0x7FFFFFFFFFFFFFFF || i < -0x8000000000000000 then indexError s!"cannot fit '{← typeName v}' into an index-sized integer"
    let n := (← c.get).size
    let i := if i < 0 then i + n else i
    if i < 0 || i ≥ n then indexError "deque index out of range"
    return i.toNat
  regS dequeT "__getitem__" "i, /" fun v a => do let c ← dq v; let i ← idx c a[0]!; return (← c.get).get! i
  regS dequeT "__setitem__" "i, x, /" fun v a => do let c ← dq v; let i ← idx c a[0]!; c.modify (·.set! i a[1]!); return .none
  regS dequeT "__delitem__" "i, /" fun v a => do
    let c ← dq v
    let i ← idx c a[0]!
    c.modify fun d => d.ofArray (arrErase d.toArray i); return .none
  regS dequeT "__len__" "" fun v _ => return .int (← (← dq v).get).size
  regS dequeT "__iter__" "" fun v _ => dequeIter "_deque_iterator" v false
  regS dequeT "__reversed__" "" fun v _ => dequeIter "_deque_reverse_iterator" v true
  regS dequeT "__sizeof__" "" fun v _ => do return .int ((← sizesOf (typeOf v)).1 + 528 * ((← (← dq v).get).size / 64 + 1))
  regGet dequeT "maxlen" fun v => return ((← (← dq v).get).max.map fun n => Value.int n).getD .none
  regV dequeT "__hash__" .none
  regS dequeT "__repr__" "" fun v _ => do
    -- through a list, in CPython
    let s ← withReprGuard v "[...]" <| recurse " while getting the repr of an object" do
      let d ← (← dq v).get
      let xs ← (← if isCls (typeOf v) dequeT then pure d.toArray else toArr v).toList.mapM reprV
      return s!"{← shortName v}([{", ".intercalate xs}]{match d.max with | some n => s!", maxlen={n}" | none => ""})"
    return .str s
  regS dequeT "__reduce__" "" fun v _ => do
    let d ← (← dq v).get
    let st ← askState v
    let args := match d.max with | some n => #[.tuple #[], .int n] | none => #[]
    return .tuple #[typeOf v, .tuple args, st, ← getIter v]
  for (n, op) in cmpOps do
    regS dequeT n "other, /" fun v a => do
      if !(← isDq a[0]!) then return .notImpl
      let x ← (← dq v).get
      let y ← (← dq a[0]!).get
      if op == .eq || op == .notEq then
        if v.is a[0]! then return .bool (op == .eq)
        if x.size != y.size then return .bool (op == .notEq)
      recurse " in comparison" do
        if isCls (typeOf v) dequeT && isCls (typeOf a[0]!) dequeT then
          let (x, y) := (x.toArray, y.toArray)
          if x.all mute && y.all mute then return .bool (← seqCmp op x y)
        -- a comparison may change the queues, and the iterators find it
        let (i, j) := (← getIter v, ← getIter a[0]!)
        repeat do
          let x ← nextV i
          let y ← nextV j
          if x matches .unbound || y matches .unbound then
            let (x, y) := (!(x matches .unbound), !(y matches .unbound))
            return .bool (match op with | .eq => x == y | .notEq => x != y | .lt => y | .ltE => !x | .gt => x | _ => !y)
          if !(← if x.is y then pure true else eqv x y) then return .bool (← truthy (← richcmp op x y))
        return .none
  let limit (d : Deque) (xs : Array Value) : Deque :=
    { d with front := #[], back := match d.max with | some m => xs.extract (xs.size - m) xs.size | none => xs, ver := d.ver + 1 }
  regS dequeT "__add__" "other, /" fun v a => do
    if !(← isDq a[0]!) then typeError s!"can only concatenate deque (not \"{← typeName a[0]!}\") to deque"
    let r ← copy v
    extend (← dq r) a[0]! false
    return r
  regS dequeT "__iadd__" "other, /" fun v a => do extend (← dq v) a[0]! false; return v
  let times (v n : Value) (inplace : Bool) : M Value := do
    let k ← index n
    let r ← if inplace then pure v else copy v
    let c ← dq r
    let d ← c.get
    let n := d.size
    if n == 0 || k == 1 then return r
    if k ≤ 0 then c.modify (limit · #[]); return r
    if d.max.isNone && n * k.toNat > 0x7FFFFFFFFFFFFFF then outOfMemory
    -- what is repeated is what the object says that it holds, unless there is only one item
    let xs ← if n == 1 || isCls (typeOf r) dequeT then pure d.toArray else toArr r
    let k := match d.max with | some m => min k ((m + n - 1) / n) | none => k
    c.modify fun d => limit d (d.toArray ++ repArr xs (k - 1))
    return r
  regS dequeT "__mul__" "n, /" fun v a => times v a[0]! false
  regS dequeT "__rmul__" "n, /" fun v a => times v a[0]! false
  regS dequeT "__imul__" "n, /" fun v a => times v a[0]! true
  regClass dequeT "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  for (k, rev) in [("_deque_iterator", false), ("_deque_reverse_iterator", true)] do
    let t := iterT k
    let st (v : Value) : M (Cell (Array Value)) := do
      let .iter _ r := v | typeError "bad iterator"
      match ← (r.ref Iter).get with | .fn _ s => return s | _ => mkCell #[]
    regStatic t "__new__" fun a _ => do
      if a.size < 2 then typeError "function takes at least 1 argument (0 given)"
      if a.size > 3 then typeError s!"function takes at most 2 arguments ({a.size - 1} given)"
      if !(← isDq a[1]!) then typeError s!"argument 1 must be collections.deque, not {← typeName a[1]!}"
      dequeIter k a[1]! rev (← index (opt a 2 (.int 0))).toNat
    regS t "__length_hint__" "" fun v _ => do
      match ← (← st v).get with
      | #[d, .int i] => return .int (((← (← dq d).get).size : Int) - i)
      | _ => return .int 0
    regS t "__reduce__" "" fun v _ => do
      match ← (← st v).get with
      | #[d, i] => return .tuple #[t, .tuple #[d, i]]
      | _ => return .tuple #[t, .tuple #[← mkInst dequeT ({} : Deque), .int 0]]

/-- State of a defaultdict beside its items: the factory is the first slot value. -/
def factoryOf (v : Value) : BaseIO Value := do
  match v with | .obj _ d _ => return (← rdDict d).slots[0]?.getD .none | _ => return .none

def initDicts : BaseIO Unit := do
  if let .cls r := defaultdictT then modCls r ({ · with layout := defaultdictT, nslots := 1 })
  let setF (v f : Value) : BaseIO Unit := do
    if let .obj _ d _ := v then modDict d fun d => { d with slots := if d.slots.isEmpty then #[f] else d.slots.set! 0 f }
  let dictInit ← match dictT with | .cls r => pure (((← rdDict (← rdCls r).ns).getStr? "__init__").getD .none) | _ => pure .none
  let dOf (v : Value) : M U := do match v.prim with | .dict r => return r | _ => typeError "expected a dict"
  regStatic defaultdictT "__new__" fun a _ => do newObj a[0]! (← newDict Dict.empty)
  reg defaultdictT "__init__" fun a kw => do
    let f := opt a 1
    if !(f matches .none) && !(← isCallable f) then typeError "first argument must be callable or None"
    setF a[0]! f
    callKw dictInit (#[a[0]!] ++ a.extract 2 a.size) kw
  regGet defaultdictT "default_factory" (fun v => factoryOf v) (some fun v x => setF v (if x matches .unbound then .none else x)) true
  regS defaultdictT "__missing__" "key, /" fun v a => do
    let f ← factoryOf v
    if f matches .none then keyError a[0]!
    let x ← call f #[]
    setitem v a[0]! x
    return x
  regS defaultdictT "__repr__" "" fun v _ => do
    let f ← factoryOf v
    let fr ← if f matches .none then pure "None" else withReprGuard v "..." (reprV f)
    return .str s!"{← shortName v}({fr}, {← reprV (.dict (← dOf v))})"
  let copy (v : Value) : M Value := do call (typeOf v) #[← factoryOf v, v]
  regS defaultdictT "copy" "" fun v _ => copy v
  regS defaultdictT "__copy__" "" fun v _ => copy v
  regS defaultdictT "__reduce__" "" fun v _ => do
    let f ← factoryOf v
    return .tuple #[typeOf v, .tuple (if f matches .none then #[] else #[f]), .none, .none, ← getIter (← callMeth v "items" #[])]
  regS defaultdictT "__or__" "other, /" fun v a => do
    if !(a[0]!.prim matches .dict _) then return .notImpl
    let r ← copy v
    discard <| callMeth r "update" #[a[0]!]
    return r
  regS defaultdictT "__ror__" "other, /" fun v a => do
    if !(a[0]!.prim matches .dict _) then return .notImpl
    let r ← call (typeOf v) #[← factoryOf v, a[0]!]
    discard <| callMeth r "update" #[v]
    return r
  regClass defaultdictT "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  -- OrderedDict: dicts keep insertion order already
  let isOd (v : Value) : BaseIO Bool := isSubclassRaw (typeOf v) odictT
  let plain (v : Value) : BaseIO Bool := do
    -- subclasses may override item access
    return isCls (typeOf v) odictT
  regStatic odictT "__new__" fun a _ => do newObj a[0]! (← newDict { Dict.empty with slots := #[.int 0] })
  let update (v : Value) (args : Array Value) (kw : Kw) (fn : String) : M Unit := do
    if args.size > 1 then typeError s!"{fn}() takes at most 1 positional argument ({args.size} given)"
    if let some o := args[0]? then
      let pairs ← match o.prim with
        | .dict r => if (o matches .dict _) || (← plain o) then pure (some (← rdDict r).items) else pure none
        | _ => pure none
      match pairs with
      | some kvs => for (k, x) in kvs do setitem v k x
      | none =>
        if let some keys ← tryAttr o "keys" then
          forEach (← call keys #[]) fun k => do setitem v k (← getitem o k); return true
        else
          let o ← match ← tryAttr o "items" with | some items => call items #[] | none => pure o
          let i ← mkCell 0
          forEach o fun p => do
            let n ← i.get
            i.set (n + 1)
            let xs ← match ← iterOpt p with | some it => toArr it | none => typeError s!"cannot convert dictionary update sequence element #{n} to a sequence"
            if xs.size != 2 then valueError s!"{if xs.size > 2 then "too many values to unpack (expected 2)" else s!"need more than {xs.size} value{pl xs.size} to unpack"}"
            setitem v xs[0]! xs[1]!
            return true
    for (k, x) in kw do setitem v (← argKey k) x
  reg odictT "__init__" fun a kw => do update a[0]! (a.extract 1 a.size) kw "expected at most 1 arguments, got 2" |> fun x => (if a.size > 2 then typeError s!"expected at most 1 arguments, got {a.size - 1}" else x); return .none
  reg odictT "update" fun a kw => do
    if a.size > 2 then typeError s!"update() takes at most 1 positional argument ({a.size - 1} given)"
    update a[0]! (a.extract 1 a.size) kw "update"; return .none
  regS odictT "move_to_end" "key, last=" fun v a => do
    let r ← dOf v
    let k := a[0]!
    let toEnd ← optBool a[1]! true
    let edge (d : Dict) : Option (Nat × Entry) := if toEnd then prevEntry d 0 else nextEntry d 0
    let some (_, x) := edge (← rdDict r) | keyError k
    if x.k.is k then return .none
    let some i ← Dict.findIn r (← hashV k) k eqv | keyError k
    let d ← rdDict r
    let e ← readAt d.entries i
    if let some (_, x) := edge d then if x.h == e.h && x.k.is e.k then return .none
    if toEnd then modDict r fun d => (d.eraseAt i).push e.h e.k e.v
    else
      modDict r fun d =>
        let rest := d.eraseAt i
        rest.entries.foldl (fun n x => match x.k with | .unbound => n | _ => n.push x.h x.k x.v) ({ Dict.empty.push e.h e.k e.v with slots := d.slots.set! 0 (.int (odState d / 2 ^ 32 + 1)), guard := d.guard })
    return .none
  regS odictT "popitem" "last=" fun v a => do
    let r ← dOf v
    let last ← optBool a[0]! true
    let d ← rdDict r
    if d.live == 0 then keyError (.str "dictionary is empty")
    let e := if last then (prevEntry d 0).map (·.2) else (nextEntry d 0).map (·.2)
    let some e := e | return .none
        return .tuple #[e.k, (← dictDel r e.k).getD e.v]
  regS odictT "__delitem__" "key, /" fun v a => do
    if (← dictDel (← dOf v) a[0]!).isNone then keyError a[0]!
    return .none
  regS odictT "pop" "key, default=" fun v a => do
    let r ← dOf v
    let k := a[0]!
    if let some x ← dictDel r k then return x
    if !(a[1]! matches .unbound) then return a[1]!
    keyError k
  regS odictT "setdefault" "key, default=" fun v a => do
    let x := dUnb a[1]! .none
    if ← contains v a[0]! then return ← getitem v a[0]!
    setitem v a[0]! x
    return x
  regS odictT "clear" "" fun v _ => do
    let r ← dOf v
    if (← rdDict r).entries.size > 0 then tellDict r .unbound
    modDict r fun d => { Dict.empty with slots := #[.int (odState d / 2 ^ 32 + 1)], guard := d.guard }
    return .none
  regS odictT "copy" "" fun v _ => do
    let r ← call (typeOf v) #[]
    if let (.obj _ src _, .obj _ dst _) := (v, r) then
      let s ← rdDict src
      modDict dst fun d => { s with slots := d.slots, guard := d.guard }
    if ← plain v then
      let d ← rdDict (← dOf v)
      for (k, _) in d.items do discard <| getitem (.dict (← dOf v)) k
      modDict (← dOf r) fun o => { d with slots := o.slots, guard := o.guard, fwd := none }
    else
      for k in (← rdDict (← dOf v)).keys do setitem r k (← getitem v k)
    return r
  regSClass odictT "fromkeys" "iterable, value=" fun c a => do
    let r ← call c #[]
    forEach a[0]! fun k => do setitem r k (dUnb a[1]! .none); return true
    return r
  for (n, base, k) in [("keys", keysT, 0), ("values", valuesT, 1), ("items", itemsT, 2)] do
    let t ← mkCls "builtins" s!"odict_{n}" base (final := true)
    regS odictT n "" fun v _ => Containers.ownView k t v
    regS t "__repr__" "" fun v _ => do let s ← reprV v.prim; return .str (if s.startsWith "dict_" then "o" ++ s else s)
  regS odictT "__reversed__" "" fun v _ => do heldIter v (← odictIter (← dOf v) 9)
  regS odictT "__sizeof__" "" fun v _ => do
    let d ← rdDict (← dOf v)
    let (n, slots) := tableSize d
    return .int ((← sizesOf (typeOf v)).1 + n + 8 * slots + 32 * d.live : Nat)
  regS odictT "__eq__" "other, /" fun v a => do
    match a[0]!.prim with
    | .dict y =>
      if !(← recurse " in comparison" do dictEq (← dOf v) y) then return .bool false
      if ← isOd a[0]! then
        let dx ← dOf v
        let state (r : U) : BaseIO (Nat × Nat) := do let d ← rdDict r; return (odState d, d.live)
        let (sx, sy) := (← state dx, ← state y)
        let ky := (← rdDict y).keys
        let kx := (← rdDict dx).keys
        for u in kx, w in ky do
          let eq ← eqv u w
          if (← state dx) != sx || (← state y) != sy then raise "RuntimeError" "OrderedDict mutated during iteration"
          if !eq then return .bool false
        return .bool (kx.size == ky.size)
      return .bool true
    | _ => return .notImpl
  regS odictT "__ne__" "other, /" fun v a => do
    match ← callMeth v "__eq__" #[a[0]!] with | .bool b => return .bool !b | r => return r
  regV odictT "__hash__" .none
  regS odictT "__repr__" "" fun v _ => do
    -- through a copy, in CPython
    let s ← withReprGuard v "..." <| recurse (units := 2) " while getting the repr of an object" do
      let n ← shortName v
      let d ← rdDict (← dOf v)
      if d.live == 0 then return n ++ "()"
      for k in d.slots.extract 1 d.slots.size do if (← d.find (← hashV k) k eqv).isNone then keyError k
      let items := (← rdDict (← dref (← dictCopy v))).items
      let xs ← items.toList.mapM fun (k, x) => return s!"{← reprV k}: {← reprV x}"
      return n ++ "({" ++ ", ".intercalate xs ++ "})"
    return .str s
  regS odictT "__reduce__" "" fun v _ => do
    let st ← askState v
    return .tuple #[typeOf v, .tuple #[], st, .none, ← getIter (← callMeth v "items" #[])]
  regS odictT "__or__" "other, /" fun v a => do
    if !(a[0]!.prim matches .dict _) then return .notImpl
    let r ← call (typeOf v) #[v]
    update r #[a[0]!] #[] "update"
    return r
  regS odictT "__ror__" "other, /" fun v a => do
    if !(a[0]!.prim matches .dict _) then return .notImpl
    let r ← call (typeOf v) #[a[0]!]
    update r #[v] #[] "update"
    return r
  regS odictT "__ior__" "other, /" fun v a => do update v #[a[0]!] #[] "update"; return v
  regGet odictT "__dict__" instDict (some setOwnDict)
  -- fields of named tuples: index, docstring
  let tg (v : Value) : M (Cell (Array Value)) := payload (Array Value) v
  regNew tupleGetterT "index, doc, /" fun c a => do discard <| index a[0]!; mkInst c a
  regS tupleGetterT "__get__" "instance, owner=, /" fun v a => do
    match a[0]!.prim with
    | .none => return v
    | .tuple xs =>
      let i ← index (← (← tg v).get)[0]!
      match xs[i.toNat]? with | some x => return x | none => indexError "tuple index out of range"
    | _ => typeError s!"descriptor for index '{← strV (← (← tg v).get)[0]!}' for tuple subclasses doesn't apply to '{← typeName a[0]!}' object"
  regS tupleGetterT "__set__" "instance, value, /" fun _ _ => attrError "can't set attribute"
  regS tupleGetterT "__delete__" "instance, /" fun _ _ => attrError "can't delete attribute"
  regGet tupleGetterT "__doc__" (fun v => return (← (← tg v).get)[1]!) (some fun v x => do (← tg v).modify (·.set! 1 (if x matches .unbound then .none else x))) true
  regS tupleGetterT "__reduce__" "" fun v _ => do return .tuple #[tupleGetterT, .tuple (← (← tg v).get)]
  regS tupleGetterT "__repr__" "" fun v _ => do
    let a ← (← tg v).get
    return .str s!"_tuplegetter({← reprV a[0]!}, {← reprV a[1]!})"
  defMod "_collections" do
    return [("deque", dequeT), ("defaultdict", defaultdictT), ("OrderedDict", odictT), ("_tuplegetter", tupleGetterT),
      ("_deque_iterator", iterT "_deque_iterator"), ("_deque_reverse_iterator", iterT "_deque_reverse_iterator"),
      ← fnS "_collections" "_count_elements" "mapping, iterable, /" fun a => do
        match a[0]! with
        | .dict r => forEach a[1]! (bump r)
        | m =>
          -- `dict.get` and item assignment, unless overridden, work on the payload
          let direct ← match m, ← lookupMro (← typeOfM m) "get", ← lookupMro (← typeOfM m) "__setitem__" with
            | .obj _ _ (.dict r), some (.bi ..), some (.bi ..) => pure (some r)
            | _, _, _ => pure none
          match direct with
          | some r => forEach a[1]! (bump r)
          | none =>
            let get ← getattr m "get"
            forEach a[1]! fun k => do setitem m k (← binop .add (← call get #[k, .int 0]) (.int 1)); return true
        return .none]

initialize initDeque
initialize initDicts

end LeanPython.VM
