/- Slots of types and special methods, in both directions (`wrap_*`, `slot_*`, `update_one_slot`, `inherit_slots` of `Objects/typeobject.c`). -/
import LeanPython.VM.Capi.Core
import LeanPython.VM.Capi.SlotTable
set_option autoImplicit false

namespace LeanPython.VM.Capi
open Ffi (peek peek32 poke32 peek8 poke8 sym? usz toI int32)
open Off

-- ============================================================
-- Functions of C made from closures
-- ============================================================

/-- What a C function made by `mkStub` does: it takes five words at most, those not given being arbitrary. -/
abbrev Clo := USize → USize → USize → USize → USize → BaseIO USize
initialize stubs : Cell (Array Clo) ← mkCell #[]

@[export PyLean_stub] def stubRun (i a b c d e : USize) : BaseIO USize := do
  match (← stubs.get)[i.toNat]? with
  | some f => f a b c d e
  | none => return 0

-- Entry points, 16 bytes each: they put their number before the arguments.
@[extern c inline "({\n%:ifdef __APPLE__\n__asm__(\".ifndef _PyLean_stubs\\n.pushsection __TEXT,__text,regular,pure_instructions\\n.p2align 4\\n.globl _PyLean_stubs\\n_PyLean_stubs:\\n.rept 32768\\n.p2align 4\\n adr x16, .\\n b 1f\\n.endr\\n1: adrp x17, _PyLean_stubs@PAGE\\n add x17, x17, _PyLean_stubs@PAGEOFF\\n sub x16, x16, x17\\n lsr x16, x16, 4\\n mov x5, x4\\n mov x4, x3\\n mov x3, x2\\n mov x2, x1\\n mov x1, x0\\n mov w0, w16\\n b _PyLean_stub\\n.popsection\\n.endif\\n\");\n%:else\n__asm__(\".ifndef PyLean_stubs\\n.pushsection .text\\n.p2align 4\\n.globl PyLean_stubs\\nPyLean_stubs:\\n.set i_, 0\\n.rept 32768\\n.p2align 4\\nmovl $i_, %eax\\njmp 1f\\n.set i_, i_+1\\n.endr\\n1: movq %r8, %r9\\nmovq %rcx, %r8\\nmovq %rdx, %rcx\\nmovq %rsi, %rdx\\nmovq %rdi, %rsi\\nmovl %eax, %edi\\njmp PyLean_stub\\n.popsection\\n.endif\\n\");\n%:endif\nextern char PyLean_stubs[]; (size_t)PyLean_stubs + 16 * #1; })"]
private opaque stubPrim (i : USize) : BaseIO USize
@[noinline] private def stubAddr (i : USize) : BaseIO USize := stubPrim i

/-- Address of a C function that runs `f`. It stays for ever. -/
def mkStub (f : Clo) : M USize := do
  let n := (← stubs.get).size
  if n ≥ 32768 then raise "NotImplementedError" "too many functions given to C"
  stubs.modify (·.push f)
  stubAddr n.toUSize

-- ============================================================
-- Access to the slots of a type
-- ============================================================

/-- Address of a slot in type `t`, 0 if the type lacks the structure that has it. -/
@[inline] def slotAt (t group off : USize) : BaseIO USize := do
  if group == 0 then return t + off
  let p ← peek (t + group)
  return if p == 0 then 0 else p + off
def slotGet (t group off : USize) : BaseIO USize := do
  let a ← slotAt t group off
  if a == 0 then return 0 else peek a
/-- Offsets of a slot by name. -/
def slotOff (n : String) : USize × USize := match slotIds.find? (·.1 == n) with
  | some (_, o, g) => (g, o)
  | none => (0, 0)

-- ============================================================
-- Special methods that call a slot written in C
-- ============================================================

/-- Raise the exception that C code left, if any. -/
def check : M Unit := do if let some e ← getErr then throw e
def systemError {α : Type} (m : String) : M α := raise "SystemError" m
/-- Call a C function with objects, then words; `unbound` is NULL. -/
def callV (f : USize) (vs : Array Value) (ws : Array USize := #[]) : M USize := .of do
  let n := vs.size
  if n == 0 || n > 3 || ws.size > 2 then return ← (many f vs ws).run
  let p ← one vs 0
  let q ← one vs 1
  let s ← one vs 2
  let (v, w) := if ws.isEmpty then ((0 : USize), (0 : USize)) else (ws[0]!, ws[1]?.getD 0)
  let r ← (if n == 1 then callC f p v w else if n == 2 then callC f p q v w else callC f p q s v w).run
  decRef? p
  decRef? q
  decRef? s
  return r
where
  one (vs : Array Value) (i : Nat) : BaseIO USize := do
    if h : i < vs.size then if vs[i] matches .unbound then return 0 else toC vs[i] else return 0
  many (f : USize) (vs : Array Value) (ws : Array USize) : M USize := do
    let mut ps := #[]
    for v in vs do ps := ps.push (← if v matches .unbound then pure 0 else toC v)
    let n := vs.size
    let a (i : Nat) : USize := if i < n then ps[i]! else ws[i - n]?.getD 0
    let r ← (callC f (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7)).toBaseIO
    for p in ps do decRef? p
    match r with | .ok r => return r | .error e => throw e

def nArgs (a : Array Value) (n : Nat) : M Unit := do
  if a.size != n + 1 then typeError s!"expected {n} argument{if n == 1 then "" else "s"}, got {a.size - 1}"
/-- Result of a C function that returns -1 for an error. -/
def intRes (r : USize) : M Int := do
  let n := int32 (toI r)
  if n == -1 then check
  return n
def sizeRes (r : USize) : M Int := do
  let n := toI r
  if n == -1 then check
  return n
def statusRes (r : USize) : M Value := do
  discard <| status r
  return .none
/-- Position given to `sq_item` and its like: negative ones count from the end. -/
def getIndex (self i : Value) (t : USize) : M USize := do
  let n ← index i
  if n > 0x7fffffffffffffff || n < -0x8000000000000000 then raise "OverflowError" s!"cannot fit '{← typeName i}' into an index-sized integer"
  if n < 0 then
    let (g, o) := slotOff "sq_length"
    let f ← slotGet t g o
    if f != 0 then return usz (n + (← sizeRes (← callV f #[self])))
  return usz n

/-- Python functions with their arguments in a tuple and a dictionary, NULL if there is no keyword. -/
def packKw (kw : Kw) : M Value := do
  if kw.isEmpty then return .unbound
  mkDict (← dictOfKw kw)

/-- The functions of the slots of classes written in Python (`slot_tp_repr`...), by slot. -/
initialize genericStubs : Cell (Std.HashMap String USize) ← mkCell {}
/-- Those of `tp_iter` and `tp_iternext`, and `_PyObject_NextNotImplemented`, once there are any. -/
initialize iterStubs : Cell (USize × USize × USize) ← mkCell (0, 0, 0)
/-- That of `sq_contains`. -/
initialize hasStub : Cell USize ← mkCell 0
@[extern c inline "({ extern char PySlice_Type[]; (size_t)PySlice_Type; })"] private opaque sliceTyP (u : Unit) : USize
/-- `del a[:]` of a list that is empty: lxml begins each of its iterators so. -/
def cutsNothing (a k : USize) : BaseIO Bool := do
  if a == 0 || k == 0 then return false
  if (← tyOf a) != (← listTy) then return false
  if (← peek (a + Off.var.ob_size)) != 0 then return false
  if (← tyOf k) != sliceTyP () then return false
  for o in [Off.slice.start, Off.slice.stop, Off.slice.step] do
    if (← peek (k + o)) != noneC then return false
  return true

/-- `__setattr__` of a base class must not skip the slot of a class between it and the object. -/
def hackCheck (self : Value) (f : USize) (what : String) : M Unit := do
  let t ← typeOfM self
  let .cls r := t | return
  let slotOfClass (c : Value) : M USize := do peek ((← typeC c) + ty.tp_setattro)
  let gen ← genericSlot "tp_setattro"
  let mine ← slotOfClass t
  let mut start ← typeC t
  for c in (← rdCls r).mro.reverse do
    let s ← slotOfClass c
    if s != gen && s == mine then start ← typeC c; break
  while start != 0 do
    let s ← peek (start + ty.tp_setattro)
    if s == f then return
    if s != gen then typeError s!"can't apply this {what} to {← clsName t} object"
    start ← peek (start + ty.tp_base)
where
  genericSlot (n : String) : M USize := do return (← genericStubs.get).getD n 0

/-- The function of a slot wrapper: `args` begins with the object. In an `Option`: as a plain function of `a` and `kw`, it would
look at `wrap` at each call. -/
def wrapFn (wrap : String) (f : USize) : Option Fn :=
  let one (n : Nat) (k : Array Value → M Value) : Fn := fun a kw => do
    if !kw.isEmpty then typeError "wrapper takes no keyword arguments"
    nArgs a n
    k a
  let obj (args : Array Value) : M Value := do result (← callV f args)
  let cmp (op : Nat) : Fn := one 1 fun a => do result (← callV f #[a[0]!, a[1]!] #[op.toUSize])
  match wrap with
  | "wrap_unaryfunc" => some <| one 0 obj
  | "wrap_binaryfunc" | "wrap_binaryfunc_l" => some <| one 1 obj
  | "wrap_binaryfunc_r" => some <| one 1 fun a => obj #[a[1]!, a[0]!]
  | "wrap_ternaryfunc" => some <| fun a kw => do
    if !kw.isEmpty then typeError "wrapper takes no keyword arguments"
    arity "" (a.extract 1 a.size) 1 2
    obj #[a[0]!, a[1]!, a[2]?.getD .none]
  | "wrap_ternaryfunc_r" => some <| fun a kw => do
    if !kw.isEmpty then typeError "wrapper takes no keyword arguments"
    arity "" (a.extract 1 a.size) 1 2
    obj #[a[1]!, a[0]!, a[2]?.getD .none]
  | "wrap_inquirypred" => some <| one 0 fun a => return .bool ((← intRes (← callV f a)) != 0)
  | "wrap_lenfunc" | "wrap_hashfunc" => some <| one 0 fun a => return .int (← sizeRes (← callV f a))
  | "wrap_indexargfunc" => some <| one 1 fun a => do
    let n ← index a[1]!
    if n > 0x7fffffffffffffff || n < -0x8000000000000000 then raise "OverflowError" s!"cannot fit '{← typeName a[1]!}' into an index-sized integer"
    result (← callV f #[a[0]!] #[usz n])
  | "wrap_sq_item" => some <| one 1 fun a => do result (← callV f #[a[0]!] #[← getIndex a[0]! a[1]! (← typeC (← typeOfM a[0]!))])
  | "wrap_sq_setitem" => some <| one 2 fun a => do
    let i ← getIndex a[0]! a[1]! (← typeC (← typeOfM a[0]!))
    let v ← toC a[2]!
    let r ← callV f #[a[0]!] #[i, v]
    decRef v
    statusRes r
  | "wrap_sq_delitem" => some <| one 1 fun a => do statusRes (← callV f #[a[0]!] #[← getIndex a[0]! a[1]! (← typeC (← typeOfM a[0]!)), 0])
  | "wrap_objobjproc" => some <| one 1 fun a => return .bool ((← intRes (← callV f a)) != 0)
  | "wrap_objobjargproc" => some <| one 2 fun a => do statusRes (← callV f a)
  | "wrap_delitem" => some <| one 1 fun a => do statusRes (← callV f a #[0])
  | "wrap_setattr" => some <| one 2 fun a => do hackCheck a[0]! f "__setattr__"; statusRes (← callV f a)
  | "wrap_delattr" => some <| one 1 fun a => do hackCheck a[0]! f "__delattr__"; statusRes (← callV f a #[0])
  | "wrap_call" => some <| fun a kw => do obj #[a[0]!, .tuple (a.extract 1 a.size), ← packKw kw]
  | "wrap_init" => some <| fun a kw => do
    let r ← statusRes (← callV f #[a[0]!, .tuple (a.extract 1 a.size), ← packKw kw])
    -- the caller of the class would find it
    if ← errSet then
      let who ← reprV (← typeOfM a[0]!)
      return ← resultAll noneC (pure who)
    return r
  | "wrap_del" => some <| one 0 fun a => do discard <| callV f a; check; return .none
  | "wrap_next" => some <| one 0 fun a => do
    let r ← callV f a
    if r == 0 then check; throw (← mkExc (excT "StopIteration") #[])
    result r
  | "wrap_descr_get" => some <| fun a kw => do
    if !kw.isEmpty then typeError "wrapper takes no keyword arguments"
    arity "" (a.extract 1 a.size) 1 2
    let opt (v : Value) : Value := if v matches .none then .unbound else v
    let (o, t) := (opt a[1]!, opt (a[2]?.getD .none))
    if o matches .unbound then if t matches .unbound then typeError "__get__(None, None) is invalid"
    obj #[a[0]!, o, t]
  | "wrap_descr_set" => some <| one 2 fun a => do statusRes (← callV f a)
  | "wrap_descr_delete" => some <| one 1 fun a => do statusRes (← callV f a #[0])
  | "wrap_buffer" => some <| fun a kw => do
    if !kw.isEmpty then typeError "wrapper takes no keyword arguments"
    arity "" (a.extract 1 a.size) 1 1
    let n ← index a[1]!
    if n > 0x7fffffffffffffff || n < -0x8000000000000000 then raise "OverflowError" s!"cannot fit '{← typeName a[1]!}' into an index-sized integer"
    if n > 0x7fffffff || n < -0x80000000 then raise "OverflowError" "buffer flags out of range"
    (← wrapBuffer.get) a[0]! f (usz n)
  | "wrap_releasebuffer" => some <| fun a kw => do
    if !kw.isEmpty then typeError "wrapper takes no keyword arguments"
    arity "" (a.extract 1 a.size) 1 1
    let .mview r := a[1]!.prim | typeError "expected a memoryview object"
    let m ← (r.ref MView).get
    -- its release runs the function of the slot
    if m.released then valueError "memoryview's buffer has already been released"
    if m.obj matches .none then return .none
    if !(← m.obj.is a[0]!) then valueError "memoryview's buffer is not this object"
    callMeth a[1]! "release" #[]
  | "richcmp_lt" => some <| cmp 0
  | "richcmp_le" => some <| cmp 1
  | "richcmp_eq" => some <| cmp 2
  | "richcmp_ne" => some <| cmp 3
  | "richcmp_gt" => some <| cmp 4
  | "richcmp_ge" => some <| cmp 5
  | w => some fun _ _ => raise "NotImplementedError" s!"{w} is not supported"

/-- Slot of the types in C behind a method, known by the address of its cell: name of the slot, function. -/
initialize wrapped : Cell (Std.HashMap USize (String × USize)) ← mkCell {}

/-- `add_operators`: methods for the slots that a type in C has filled. -/
def addOperators (c : Value) (t : USize) : M Unit := do
  let .cls r := c | return
  let ns := (← rdCls r).ns
  let noHash ← sym? "PyObject_HashNotImplemented"
  for d in slotDefs do
    if d.wrap == "" then continue
    let f ← slotGet t d.group d.off
    if f == 0 || ((← rdDict ns).getStr? d.name).isSome then continue
    if d.slot == "tp_hash" && some f == noHash then modDict ns (·.setStr d.name .none); continue
    let some run := wrapFn d.wrap f | continue
    let name := d.name
    let fn : Fn := fun a kw => do
      let some self := a[0]? | typeError s!"descriptor '{name}' of '{← clsName c}' object needs an argument"
      if !(← isSubclassRaw (← typeOfM self) c) then
        typeError s!"descriptor '{name}' requires a '{← clsName c}' object but received a '{← typeName self}'"
      run a kw
    let (doc, sig) := splitDoc d.name d.doc
    let u ← mkU ({ fn, owner := c, doc, sig } : NFn)
    wrapped.modify (·.insert u.addr (d.slot, f))
    modDict ns (·.setStr d.name (.bi d.name 2 u))

-- ============================================================
-- Slots that call a special method
-- ============================================================

/-- How a slot finds a method of an object: the function to be called with the object first, `none` if there is no such method. -/
abbrev Find := Value → String → M (Option Value)
/-- By the class of the object, as the slots of classes written in Python do. -/
def findDyn : Find := fun self name => do
  let t ← typeOfM self
  let some f ← lookupMro t name | return none
  return some f
/-- In one class: the slots of the built-in types, which a method of a subclass may call for its base. -/
def findIn (c : Value) : Find := fun _ name => do
  let .cls r := c | return none
  return (← rdDict (← rdCls r).ns).getStr? name

def callFound (f self : Value) (args : Array Value) (kw : Kw := #[]) : M Value := do
  match f with
  | .func _ | .bi _ 1 _ | .bi _ 2 _ => callKw f (#[self] ++ args) kw
  | .none => typeError s!"'{← typeName self}' object does not support this operation"
  | _ => callKw (← bind f self (← typeOfM self)) args kw

/-- Operators with a reflected form, by slot. -/
def reflected (slot : String) : Option (String × String) :=
  let ds := slotDefs.filter (·.slot == slot)
  match ds.find? (·.wrap == "wrap_binaryfunc_l"), ds.find? (·.wrap == "wrap_binaryfunc_r") with
  | some a, some b => some (a.name, b.name)
  | _, _ => none

/-- Result of `__len__`. -/
def sizeOf_ (r : Value) : M Int := do
  let n ← index r
  if n < 0 then valueError "__len__() should return >= 0"
  if n > 0x7fffffffffffffff then raise "OverflowError" s!"cannot fit '{← typeName r}' into an index-sized integer"
  return n

/-- The C function of a slot, given how methods are found; `none` when the slot has another form that this file does not know. -/
def slotFn (slot : String) (find : Find) (own : Option Value) : Option Clo :=
  let must (self : Value) (n : String) (args : Array Value) (kw : Kw := #[]) : M Value := do
    match ← find self n with
    | some f => callFound f self args kw
    | none => raise "AttributeError" s!"'{← typeName self}' object has no attribute '{n}'"
  let name := ((slotDefs.find? (·.slot == slot)).map (·.name)).getD ""
  let size (act : M Int) : BaseIO USize := api (usz (-1)) do return usz (← act)
  let kwOf (p : USize) : M Kw := do
    if p == 0 then return #[]
    let .dict r := (← fromC p).prim | systemError "bad internal call"
    (← rdDict r).items.mapM fun (k, v) => return (← argName k, v)
  let tup (p : USize) : M (Array Value) := do
    let .tuple a := (← fromC p).prim | systemError "bad internal call"
    return a
  match slot with
  | "nb_negative" | "nb_positive" | "nb_absolute" | "nb_invert" | "nb_int" | "nb_float" | "nb_index" | "tp_iter" | "tp_repr" | "tp_str"
  | "am_await" | "am_aiter" | "am_anext" => some fun a _ _ _ _ => obj do
    let self ← fromC a
    match slot, ← find self name with
    | _, some (.none) => typeError s!"'{← typeName self}' object is not {if slot == "tp_iter" then "iterable" else "supported"}"
    | "tp_iter", none =>
      if (← find self "__getitem__").isNone then typeError s!"'{← typeName self}' object is not iterable"
      getIter self
    | _, _ => must self name #[]
  | "tp_iternext" => some fun a _ _ _ _ => do
    let q ← listStep a
    if q != 0 then return q
    api 0 do
      let self ← fromC a
      -- the end is told by NULL without an exception
      -- unless it has a value, as the result of a future that a coroutine of Cython waits for
      try toC (← must self "__next__" #[]) catch e =>
        if !(← isExc e "StopIteration") then throw e
        if (← getattr e "value") matches .none then return 0 else throw e
  | "nb_power" => some fun a b m _ _ => obj do
    let (x, y, z) := (← fromC a, ← fromC b, ← fromC m)
    if z matches .none then binary "nb_power" "__pow__" "__rpow__" x y
    else match ← find x "__pow__" with
      | some f => if ← mine x then callFound f x #[y, z] else return .notImpl
      | none => return .notImpl
  | "nb_inplace_power" => some fun a b _ _ _ => obj do must (← fromC a) "__ipow__" #[← fromC b]
  | "nb_bool" => some fun a _ _ _ _ => size do
    let self ← fromC a
    match ← find self "__bool__" with
    | some f =>
      match ← callFound f self #[] with
      | .bool b => return if b then 1 else 0
      | r => typeError s!"__bool__ should return bool, returned {← typeName r}"
    | none => return if (← sizeOf_ (← must self "__len__" #[])) != 0 then 1 else 0
  | "sq_length" | "mp_length" => some fun a _ _ _ _ => size do sizeOf_ (← must (← fromC a) "__len__" #[])
  | "sq_item" => some fun a i _ _ _ => obj do must (← fromC a) "__getitem__" #[.int (toI i)]
  | "mp_subscript" => some fun a k _ _ _ => obj do must (← fromC a) "__getitem__" #[← fromC k]
  | "sq_ass_item" => some fun a i v _ _ => int0 do
    if v == 0 then discard <| must (← fromC a) "__delitem__" #[.int (toI i)]
    else discard <| must (← fromC a) "__setitem__" #[.int (toI i), ← fromC v]
  | "mp_ass_subscript" => some fun a k v _ _ => do
    if v == 0 then if ← cutsNothing a k then return 0
    int0 do
      if v == 0 then discard <| must (← fromC a) "__delitem__" #[← fromC k]
      else discard <| must (← fromC a) "__setitem__" #[← fromC k, ← fromC v]
  | "sq_contains" => some fun a v _ _ _ => size do
    let (self, x) := (← fromC a, ← fromC v)
    match ← find self "__contains__" with
    | some .none => typeError s!"'{← typeName self}' object is not a container"
    | some f => return if ← truthy (← callFound f self #[x]) then 1 else 0
    | none => return if ← contains self x then 1 else 0
  | "sq_concat" => some fun a b _ _ _ => obj do must (← fromC a) "__add__" #[← fromC b]
  | "sq_inplace_concat" => some fun a b _ _ _ => obj do must (← fromC a) "__iadd__" #[← fromC b]
  | "sq_repeat" => some fun a n _ _ _ => obj do must (← fromC a) "__mul__" #[.int (toI n)]
  | "sq_inplace_repeat" => some fun a n _ _ _ => obj do must (← fromC a) "__imul__" #[.int (toI n)]
  | "tp_hash" => some fun a _ _ _ _ => size do
    let self ← fromC a
    if self matches .str _ | .wide _ then
      -- it stays in the block, where extensions read it afterwards
      let h ← hashV self
      poke (a + Off.ascii.hash) h.toUSize
      return h.toInt64.toInt
    match ← find self "__hash__" with
    | none | some .none => typeError s!"unhashable type: '{← typeName self}'"
    | some f =>
      let .int n := (← callFound f self #[]).prim | typeError "__hash__ method should return an integer"
      let n ← if n > 0x7fffffffffffffff || n < -0x8000000000000000 then pure (← hashV (.int n)).toInt64.toInt else pure n
      return if n == -1 then -2 else n
  | "tp_call" => some fun a args kw _ _ => obj do must (← fromC a) "__call__" (← tup args) (← kwOf kw)
  | "tp_init" => some fun a args kw _ _ => int0 do
    let r ← must (← fromC a) "__init__" (← tup args) (← kwOf kw)
    if !(r matches .none) then typeError s!"__init__() should return None, not '{← typeName r}'"
  | "tp_new" => some fun t args kw _ _ => obj do
    -- `type_new` finds the exception that was there before it
    if let some (.cls r) := own then if isCls (.cls r) typeT then if let some e ← getErr then throw e
    let c ← fromC t
    let g ← match own with
      | some o =>
        let some f ← find c "__new__" | typeError s!"cannot create '{← clsName o}' instances"
        match f with | .func _ | .bi .. => pure f | _ => bind f .unbound c
      | none => getattr c "__new__"
    let (a, k) := (← tup args, ← kwOf kw)
    -- C code calls the slot of a base for its own type
    setMine newFromC (some ())
    let r ← (callKw g (#[c] ++ a) k).toBaseIO
    setMine newFromC none
    match r with | .ok r => return r | .error e => throw e
  | "tp_finalize" => some fun a _ _ _ _ => do
    -- called while an exception may be set: it is kept
    let old ← getErr
    let act : M Unit := do
      let self ← fromC a
      if let some f ← find self "__del__" then
        try discard <| callFound f self #[] catch e => (← unraisableHook.get) e "Exception ignored in: " f
    discard <| act.toBaseIO
    if let some e := old then setErr e
    return 0
  | "tp_getattro" => some fun a n _ _ _ => obj do
    let (self, some s) := (← fromC a, (← fromC n).prim.text?) | typeError "attribute name must be string"
    match own with
    | some _ => match ← find self "__getattribute__" with
      | some f => callFound f self #[mkText s]
      | none => getattr self s
    | none => getattr self s
  | "tp_setattro" => some fun a n v _ _ => int0 do
    let (self, name) := (← fromC a, ← fromC n)
    if v == 0 then discard <| must self "__delattr__" #[name] else discard <| must self "__setattr__" #[name, ← fromC v]
  | "tp_richcompare" => some fun a b op _ _ => obj do
    let self ← fromC a
    let n := #["__lt__", "__le__", "__eq__", "__ne__", "__gt__", "__ge__"][op.toUInt32.toNat]?.getD ""
    match ← find self n with
    | none | some .none => return .notImpl
    | some f => callFound f self #[← fromC b]
  | "tp_descr_get" => some fun a o t _ _ => obj do
    let self ← fromC a
    let opt (p : USize) : M Value := if p == 0 then pure .none else fromC p
    match ← find self "__get__" with
    | none => return self
    | some f => callFound f self #[← opt o, ← opt t]
  | "tp_descr_set" => some fun a o v _ _ => int0 do
    let (self, o) := (← fromC a, ← fromC o)
    if v == 0 then discard <| must self "__delete__" #[o] else discard <| must self "__set__" #[o, ← fromC v]
  | _ => match reflected slot with
    | some (l, r) => some fun a b _ _ _ => obj do binary slot l r (← fromC a) (← fromC b)
    | none =>
      if slot.startsWith "nb_inplace_" then some fun a b _ _ _ => obj do must (← fromC a) name #[← fromC b] else none
where
  /-- Is the slot this one for the type of the object? -/
  mine (v : Value) : M Bool := do
    let t ← typeOfM v
    match own with
    | some c => isSubclassRaw t c
    | none =>
      let (g, o) := slotOff slot
      let here ← slotGet (← typeC t) g o
      return here != 0 && here == (← genericStubs.get).getD slot 0
  /-- `SLOT1BINFULL` -/
  binary (_ l r : String) (x y : Value) : M Value := do
    let maybe (self : Value) (n : String) (o : Value) : M Value := do
      match ← find self n with
      | some f => if f matches .none then return .notImpl else callFound f self #[o]
      | none => return .notImpl
    let (tx, ty) := (← typeOfM x, ← typeOfM y)
    let same := isCls tx ty
    let mut other ← if same then pure false else mine y
    if ← mine x then
      if other && own.isNone then if ← isSubclassRaw ty tx then
        let over ← match ← lookupMro ty r, ← lookupMro tx r with
          | none, _ => pure false
          | some _, none => pure true
          | some a, some b => pure !((← a.is b))
        if over then
          let v ← maybe y r x
          if !(v matches .notImpl) then return v
          other := false
      let v ← maybe x l y
      if !(v matches .notImpl) || same then return v
    if other then maybe y r x else return .notImpl

initialize concatHook.set fun inplace a b => do
  let p ← nativeOf a
  if p == 0 then return none
  let s ← peek ((← tyOf p) + Off.ty.tp_as_sequence)
  if s == 0 then return none
  -- `sq_inplace_concat`, then `sq_concat`
  let g ← if inplace then peek (s + 64) else pure 0
  let f ← if g != 0 then pure g else peek (s + 8)
  if f == 0 then return none
  return some (← result (← callV f #[a, b]))

end LeanPython.VM.Capi
