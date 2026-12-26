/- Generic aliases, unions, type variables, type aliases; `types.MappingProxyType` and `types.SimpleNamespace`. -/
import LeanPython.VM.Mod
set_option autoImplicit false

namespace LeanPython.VM
open LeanPython.AST (BinOp CmpOp UnaryOp)

structure Alias where
  origin : Value
  args : Array Value
  starred : Bool := false
  params : Option (Array Value) := none
instance : Nonempty Alias := ⟨{ origin := .none, args := #[] }⟩

/-- Type variable of any kind; `lazy` functions compute the bound and constraints. -/
structure TVar where
  name : Value
  bound : Value := .none
  lazyBound : Value := .none
  constraints : Value := .tuple #[]
  lazyCons : Value := .none
  co : Bool := false
  contra : Bool := false
  infer : Bool := false
instance : Nonempty TVar := ⟨{ name := .none }⟩

structure TAlias where
  name : Value
  params : Value := .none
  compute : Value := .none
  value : Value := .unbound
  module : Value := .none
instance : Nonempty TAlias := ⟨{ name := .none }⟩

initialize aliasT : Value ← mkCls "types" "GenericAlias" (weak := true)
initialize unionT : Value ← mkCls "types" "UnionType" (final := true)
initialize aliasIterT : Value ← mkType "generic_alias_iterator" none
initialize typeVarT : Value ← mkCls "typing" "TypeVar" (dict := true) (weak := true) (final := true)
initialize paramSpecT : Value ← mkCls "typing" "ParamSpec" (dict := true) (weak := true) (final := true)
initialize typeVarTupleT : Value ← mkCls "typing" "TypeVarTuple" (dict := true) (weak := true) (final := true)
initialize paramArgsT : Value ← mkCls "typing" "ParamSpecArgs" (weak := true) (final := true)
initialize paramKwargsT : Value ← mkCls "typing" "ParamSpecKwargs" (weak := true) (final := true)
initialize genericT : Value ← mkCls "typing" "Generic"
initialize typeAliasT : Value ← mkCls "typing" "TypeAliasType" (final := true)
initialize simpleNsT : Value ← mkCls "types" "SimpleNamespace" (dict := true)

def mkAlias (o args : Value) (starred : Bool := false) (c : Value := aliasT) : M Value := do
  let args := match args.prim with | .tuple a => a | _ => #[args]
  mkInst c ({ origin := o, args, starred } : Alias)
def mkUnion (args : Array Value) : BaseIO Value := mkInst0 unionT ({ origin := .none, args } : Alias)
def isAlias (v : Value) : BaseIO Bool := isSubclassRaw (typeOf v) aliasT
def isUnion (v : Value) : Bool := isCls (typeOf v) unionT

def callTyping (fn : String) (args : Array Value) : M Value := do call (← getattr (← importModule "typing") fn) args
def callerMod : M Value := do
  match ← curFrame.get with
  | some f => return ((← rdDict f.globals).getStr? "__name__").getD .none
  | none => return .none

/-- Text of an item in the representation of an alias. -/
def aliasItem (v : Value) : M String := do
  if v matches .ellipsis then return "..."
  if (← tryAttr v "__origin__").isSome then if (← tryAttr v "__args__").isSome then return ← reprV v
  let some q ← tryAttr v "__qualname__" | reprV v
  match ← tryAttr v "__module__" with
  | none | some .none => reprV v
  | some (.str "builtins") => strV q
  | some m => return s!"{← strV m}.{← strV q}"

def addNew (a : Array Value) (x : Value) : BaseIO (Array Value) := return if ← x.isIn a then a else a.push x

def makeParams (args : Array Value) : M (Array Value) := do
  let mut out := #[]
  for t in args do
    if t matches .cls _ then continue
    if (← tryAttr t "__typing_subst__").isSome then out ← addNew out t
    else if let some (.tuple ps) ← tryAttr t "__parameters__" then for p in ps do out ← addNew out p
  return out

def subsTvars (obj : Value) (params items : Array Value) : M Value := do
  match ← tryAttr obj "__parameters__" with
  | some (.tuple sub) =>
    if sub.isEmpty then return obj
    let mut out := #[]
    for p in sub do
      match ← p.placeIn params with
      | some i =>
        let a := items[i]?.getD .none
        if let .tuple xs := a then
          if (← lookupMro (typeOf params[i]!) "__iter__").isSome then out := out ++ xs; continue
        out := out.push a
      | none => out := out.push p
    getitem obj (.tuple out)
  | _ => return obj

def subsParams (self : Value) (args params : Array Value) (item : Value) : M (Array Value) := do
  if params.isEmpty then typeError s!"{← reprV self} is not a generic class"
  let mut items := #[]
  for x in (match item.prim with | .tuple a => a | _ => #[item]) do
    if !(x matches .cls _) then
      let sub ← match ← tryAttr x "__typing_unpacked_tuple_args__" with
        | some (.tuple t) => pure (if t.back? matches some .ellipsis then none else some t)
        | _ => pure none
      if let some t := sub then items := items ++ t; continue
    items := items.push x
  let mut item := Value.tuple items
  for p in params do
    match ← tryAttr p "__typing_prepare_subst__" with
    | none | some .none => pure ()
    | some f => item ← call f #[self, if item.prim matches .tuple _ then item else .tuple #[item]]
  items := match item.prim with | .tuple a => a | _ => #[item]
  if items.size != params.size then
    typeError s!"Too {if items.size > params.size then "many" else "few"} arguments for {← reprV self}; actual {items.size}, expected {params.size}"
  let mut out := #[]
  for a in args do
    if a matches .cls _ then out := out.push a; continue
    let unpack ← match ← tryAttr a "__typing_is_unpacked_typevartuple__" with | some b => truthy b | none => pure false
    let r ← match ← tryAttr a "__typing_subst__" with
      | some f => call f #[items[(← a.placeIn params).getD 0]!]
      | none => subsTvars a params items
    if unpack then out := out ++ (match r with | .tuple t => t | r => #[r])
    else out := out.push r
  return out

def aliasParams (v : Value) : M (Array Value) := do
  let c ← payload Alias v
  let a ← c.get
  if let some p := a.params then return p
  let p ← makeParams a.args
  c.modify ({ · with params := some p })
  return p

def unionable (v : Value) : BaseIO Bool := do
  match v with
  | .none | .cls _ => return true
  | .obj c _ _ => if isCls c unionT || isCls c typeAliasT then return true else isAlias v
  | _ => return false

def unionOf (a b : Value) : M Value := do
  let parts (v : Value) : M (Array Value) := do
    if v matches .none then return #[noneT]
    if isUnion v then return (← (← payload Alias v).get).args
    return #[v]
  let xs ← parts a
  let mut out := xs
  for y in ← parts b do
    let mut dup := false
    for x in out do
      if ← (if (← x.is y) then pure true else do if (← isAlias x) && (← isAlias y) then eqv x y else pure false) then dup := true; break
    if !dup then out := out.push y
  if out.size == 1 then return a
  mkUnion out

def lazyValue (compute : Value) : M Value := call compute #[]

/-- What a mapping proxy shows, and the proxies that it shows. -/
partial def unproxied (v : Value) : Value := match v.prim with | .mproxy x => unproxied x | _ => v

/-- How many proxies `unproxied` takes away. -/
partial def proxies (v : Value) (n : Nat := 0) : Nat := match v.prim with | .mproxy x => proxies x (n + 1) | _ => n

def initGeneric : BaseIO Unit := do
  openCls genericT
  aliasHook.set fun o a => mkAlias o a
  binHook.set fun op a b => do
    match ← moreOps op a b with
    | some r => return some r
    | none =>
      if op == .bitOr && !(a matches .none && b matches .none) then if ← unionable a then if ← unionable b then return some (← unionOf a b)
      return none
  let ga (v : Value) : M Alias := do (← payload Alias v).get
  -- GenericAlias
  regStatic aliasT "__new__" fun a kw => do
    if !kw.isEmpty then typeError "GenericAlias() takes no keyword arguments"
    if a.size != 3 then typeError s!"GenericAlias expected 2 arguments, got {a.size - 1}"
    mkAlias a[1]! a[2]! false a[0]!
  let own := ["__class__", "__origin__", "__args__", "__unpacked__", "__parameters__", "__typing_unpacked_tuple_args__", "__mro_entries__", "__reduce_ex__", "__reduce__", "__copy__", "__deepcopy__"]
  if let .cls r := aliasT then modCls r ({ · with hasGetattribute := true })
  regS aliasT "__getattribute__" "name, /" fun v a => do
    let n ← strArg a[0]! "attribute name"
    if own.contains n then
      match ← objAttr v n with | some x => return x | none => noAttr v n
    getattr (← ga v).origin n
  regS aliasT "__repr__" "" fun v _ => do
    let a ← ga v
    let xs ← a.args.toList.mapM fun x => do
      match x with
      | .list r => return "[" ++ ", ".intercalate (← (← rdList r).toList.mapM aliasItem) ++ "]"
      | x => aliasItem x
    return .str s!"{if a.starred then "*" else ""}{← aliasItem a.origin}[{if xs.isEmpty then "()" else ", ".intercalate xs}]"
  regS aliasT "__hash__" "" fun v _ => do
    let a ← ga v
    return .int ((← hashV a.origin) ^^^ (← hashV (.tuple a.args))).toInt64.toInt
  regS aliasT "__eq__" "other, /" fun v b => do
    if !(← isAlias b[0]!) then return .notImpl
    let x ← ga v
    let y ← ga b[0]!
    if x.starred != y.starred then return .bool false
    return .bool (← recurse " in comparison" do if ← eqv x.origin y.origin then eqv (.tuple x.args) (.tuple y.args) else pure false)
  reg aliasT "__call__" fun a kw => do
    let r ← callKw (← ga a[0]!).origin (a.extract 1 a.size) kw
    try setattr r "__orig_class__" a[0]!
    catch e => if !((← isExc e "AttributeError") || (← isExc e "TypeError")) then throw e
    return r
  regS aliasT "__getitem__" "item, /" fun v a => do
    let x ← ga v
    mkAlias x.origin (.tuple (← subsParams v x.args (← aliasParams v) a[0]!)) x.starred
  regS aliasT "__mro_entries__" "bases, /" fun v _ => do return .tuple #[(← ga v).origin]
  regS aliasT "__instancecheck__" "instance, /" fun _ _ => typeError "isinstance() argument 2 cannot be a parameterized generic"
  regS aliasT "__subclasscheck__" "subclass, /" fun _ _ => typeError "issubclass() argument 2 cannot be a parameterized generic"
  regS aliasT "__iter__" "" fun v _ => mkInst aliasIterT #[v]
  regS aliasT "__reduce__" "" fun v _ => do
    let x ← ga v
    if x.starred then
      return .tuple #[← builtinHere "next", .tuple #[← mkInst aliasIterT #[← mkAlias x.origin (.tuple x.args)]]]
    return .tuple #[typeOf v, .tuple #[x.origin, .tuple x.args]]
  regS aliasT "__dir__" "" fun v _ => do
    let d ← toArr (← call (← getattr (.module builtinsD) "dir") #[(← ga v).origin])
    let mut out := d
    for n in own do if !(d.any fun | .str s => s == n | _ => false) then out := out.push (.str n)
    mkList out
  for t in [aliasT, unionT] do
    regS t "__or__" "other, /" fun v a => do if ← unionable a[0]! then unionOf v a[0]! else return .notImpl
    regS t "__ror__" "other, /" fun v a => do if ← unionable a[0]! then unionOf a[0]! v else return .notImpl
    regGet t "__args__" (fun v => return .tuple (← ga v).args) none true
    regGet t "__parameters__" (fun v => return .tuple (← aliasParams v)) none
  regGet aliasT "__origin__" (fun v => return (← ga v).origin) none true
  regGet aliasT "__unpacked__" (fun v => return .bool (← ga v).starred) none true
  regGet aliasT "__typing_unpacked_tuple_args__" fun v => do
    let x ← ga v
    return if x.starred && isCls x.origin tupleT then .tuple x.args else .none
  regS aliasIterT "__iter__" "" fun v _ => return v
  regS aliasIterT "__next__" "" fun v _ => do
    let c ← payload (Array Value) v
    match ← c.get with
    | #[a] => c.set #[]; let x ← ga a; mkAlias x.origin (.tuple x.args) true
    | _ => throw (← mkExc (excT "StopIteration") #[])
  regS aliasIterT "__reduce__" "" fun v _ => do
    let i ← builtinHere "iter"
    match ← (← payload (Array Value) v).get with
    | #[a] => return .tuple #[i, .tuple #[a]]
    | _ => return .tuple #[i, .tuple #[.tuple #[]]]
  -- UnionType
  regS unionT "__repr__" "" fun v _ => do
    let xs ← (← ga v).args.toList.mapM fun x => do if isCls x noneT then return "None" else aliasItem x
    return .str (" | ".intercalate xs)
  regS unionT "__hash__" "" fun v _ => do return .int (← hashV (← call fsetT #[.tuple (← ga v).args])).toInt64.toInt
  regS unionT "__eq__" "other, /" fun v b => do
    if !isUnion b[0]! then return .notImpl
    return .bool (← recurse " in comparison" do eqv (← call setT #[.tuple (← ga v).args]) (← call setT #[.tuple (← ga b[0]!).args]))
  regS unionT "__getitem__" "item, /" fun v a => do
    let xs ← subsParams v (← ga v).args (← aliasParams v) a[0]!
    if xs.isEmpty then mkUnion xs else xs[1:].foldlM (fun x y => binop .bitOr x y) xs[0]!
  let check (sub : Bool) (v x : Value) : M Value := do
    for t in (← ga v).args do
      if !(t matches .cls _) then typeError s!"{if sub then "issubclass" else "isinstance"}() argument 2 cannot be a parameterized generic"
    for t in (← ga v).args do
      if ← (if sub then isSubclass x t else isInstance x t) then return .bool true
    return .bool false
  regS unionT "__instancecheck__" "instance, /" fun v a => check false v a[0]!
  regS unionT "__subclasscheck__" "subclass, /" fun v a => do
    if !(a[0]! matches .cls _) then typeError "issubclass() arg 1 must be a class"
    check true v a[0]!

  -- type variables
  let tv (v : Value) : M (Cell TVar) := payload TVar v
  let typeCheck (v : Value) (m : String) : M Value := do if v matches .none then return noneT else callTyping "_type_check" #[v, .str m]
  let withMod (v : Value) : M Value := do
    let m ← callerMod
    setattr v "__module__" m
    return v
  let flags (a : Array Value) (i : Nat) : M (Bool × Bool × Bool) := do
    let co ← optBool a[i]! false
    let contra ← optBool a[i+1]! false
    let infer ← optBool a[i+2]! false
    if co && contra then valueError "Bivariant types are not supported."
    if infer && (co || contra) then valueError "Variance cannot be specified with infer_variance."
    return (co, contra, infer)
  let nameArg (fn : String) (v : Value) : M Unit := do if !(v.prim matches .str _) then typeError s!"{fn}() argument 'name' must be str, not {← typeName v}"
  let vsig := parseSig "name, bound=, covariant=, contravariant=, infer_variance="
  regStatic typeVarT "__new__" fun a kw => do
    let b ← bindSig "typevar" "typevar" vsig ((a.extract 1 a.size).extract 0 1) kw
    nameArg "typevar" b[0]!
    let (co, contra, infer) ← flags b 2
    let bound ← match b[1]! with | .unbound | .none => pure Value.none | v => typeCheck v "Bound must be a type."
    let cons := a.extract 2 a.size
    if cons.size == 1 then typeError "A single constraint is not allowed"
    if cons.size > 1 && !(bound matches .none) then typeError "Constraints cannot be combined with bound=..."
    withMod (← mkInst typeVarT ({ name := b[0]!, bound, constraints := .tuple cons, co, contra, infer } : TVar))
  let lazyGet (f : TVar → Value) (val : TVar → Value) (upd : TVar → Value → TVar) (v : Value) : M Value := do
    let c ← tv v
    let t ← c.get
    if f t matches .none then return val t
    let x ← lazyValue (f t)
    c.modify (upd · x)
    return x
  regGet typeVarT "__bound__" (lazyGet (·.lazyBound) (·.bound) fun t x => { t with bound := x, lazyBound := .none })
  regGet typeVarT "__constraints__" (lazyGet (·.lazyCons) (·.constraints) fun t x => { t with constraints := x, lazyCons := .none })
  regS typeVarT "__typing_subst__" "arg" fun v a => callTyping "_typevar_subst" #[v, a[0]!]
  regStatic paramSpecT "__new__" fun a kw => do
    let b ← bindSig "paramspec" "paramspec" (parseSig "name, *, bound=, covariant=, contravariant=, infer_variance=") (a.extract 1 a.size) kw
    nameArg "paramspec" b[0]!
    let (co, contra, infer) ← flags b 2
    let bound ← match b[1]! with | .unbound | .none => pure Value.none | v => typeCheck v "Bound must be a type."
    withMod (← mkInst paramSpecT ({ name := b[0]!, bound, co, contra, infer } : TVar))
  regGet paramSpecT "__bound__" (fun v => return (← (← tv v).get).bound) none true
  regGet paramSpecT "args" fun v => mkInst paramArgsT v
  regGet paramSpecT "kwargs" fun v => mkInst paramKwargsT v
  regS paramSpecT "__typing_subst__" "arg" fun v a => callTyping "_paramspec_subst" #[v, a[0]!]
  regS paramSpecT "__typing_prepare_subst__" "alias, args" fun v a => callTyping "_paramspec_prepare_subst" #[v, a[0]!, a[1]!]
  regNew typeVarTupleT "name" fun _ a => do
    nameArg "typevartuple" a[0]!
    withMod (← mkInst typeVarTupleT ({ name := a[0]! } : TVar))
  regS typeVarTupleT "__iter__" "" fun v _ => do getIter (.tuple #[← getitem (← getattr (← importModule "typing") "Unpack") v])
  regS typeVarTupleT "__typing_subst__" "arg" fun _ _ => typeError "Substitution of bare TypeVarTuple is not supported"
  regS typeVarTupleT "__typing_prepare_subst__" "alias, args" fun v a => callTyping "_typevartuple_prepare_subst" #[v, a[0]!, a[1]!]
  for (t, n) in [(typeVarT, "TypeVar"), (paramSpecT, "ParamSpec"), (typeVarTupleT, "TypeVarTuple")] do
    regGet t "__name__" (fun v => return (← (← tv v).get).name) none true
    regS t "__reduce__" "" fun v _ => return (← (← tv v).get).name
    regS t "__mro_entries__" "bases, /" fun _ _ => typeError s!"Cannot subclass an instance of {n}"
    regS t "__repr__" "" fun v _ => do
      let x ← (← tv v).get
      return .str ((if x.infer || n == "TypeVarTuple" then "" else if x.co then "+" else if x.contra then "-" else "~") ++ (← strV x.name))
    if n != "TypeVarTuple" then
      regGet t "__covariant__" (fun v => return .bool (← (← tv v).get).co) none true
      regGet t "__contravariant__" (fun v => return .bool (← (← tv v).get).contra) none true
      regGet t "__infer_variance__" (fun v => return .bool (← (← tv v).get).infer) none true
      regS t "__or__" "other, /" fun v a => callTyping "_make_union" #[v, a[0]!]
      regS t "__ror__" "other, /" fun v a => callTyping "_make_union" #[a[0]!, v]
  for (t, n, k) in [(paramArgsT, "ParamSpecArgs", "args"), (paramKwargsT, "ParamSpecKwargs", "kwargs")] do
    regNew t "origin" fun _ a => mkInst t a[0]!
    regGet t "__origin__" (fun v => do (← payload Value v).get) none true
    regS t "__mro_entries__" "bases, /" fun _ _ => typeError s!"Cannot subclass an instance of {n}"
    regS t "__eq__" "other, /" fun v a => do
      if !isCls (typeOf a[0]!) t then return .notImpl
      return .bool (← eqv (← (← payload Value v).get) (← (← payload Value a[0]!).get))
    regV t "__hash__" .none
    regS t "__repr__" "" fun v _ => do
      let o ← (← payload Value v).get
      if isCls (typeOf o) paramSpecT then return .str s!"{← strV (← (← tv o).get).name}.{k}"
      return .str s!"{← reprV o}.{k}"
  -- Generic
  if let .cls r := genericT then modCls r ({ · with layout := objectT })
  regClassRaw genericT "__class_getitem__" fun a kw => do callKw (← getattr (← importModule "typing") "_generic_class_getitem") a kw
  regClass genericT "__init_subclass__" fun a kw => do callKw (← getattr (← importModule "typing") "_generic_init_subclass") a kw
  -- type aliases
  let ta (v : Value) : M (Cell TAlias) := payload TAlias v
  regNew typeAliasT "name, value, *, type_params=" fun _ a => do
    if !(a[0]!.prim matches .str _) then typeError s!"typealias() argument 'name' must be str, not {← typeName a[0]!}"
    let ps ← match a[2]! with
      | .unbound => pure Value.none
      | .tuple #[] => pure .none
      | .tuple t => pure (.tuple t)
      | _ => typeError "type_params must be a tuple"
    mkInst typeAliasT ({ name := a[0]!, value := a[1]!, params := ps, module := ← callerMod } : TAlias)
  let taValue (v : Value) : M Value := do
    let c ← ta v
    let t ← c.get
    if !(t.value matches .unbound) then return t.value
    let x ← lazyValue t.compute
    c.modify ({ · with value := x, compute := .none })
    return x
  regGet typeAliasT "__value__" taValue
  regGet typeAliasT "__name__" (fun v => return (← (← ta v).get).name) none true
  regGet typeAliasT "__type_params__" fun v => return match (← (← ta v).get).params with | .none => .tuple #[] | p => p
  regGet typeAliasT "__parameters__" fun v => do
    match (← (← ta v).get).params with
    | .tuple ps => return .tuple (← ps.mapM fun p => do if isCls (typeOf p) typeVarTupleT then getitem (← getattr (← importModule "typing") "Unpack") p else return p)
    | _ => return .tuple #[]
  regGet typeAliasT "__module__" fun v => return (← (← ta v).get).module
  regS typeAliasT "__repr__" "" fun v _ => return (← (← ta v).get).name
  regS typeAliasT "__reduce__" "" fun v _ => return (← (← ta v).get).name
  regS typeAliasT "__getitem__" "item, /" fun v a => do
    if (← (← ta v).get).params matches .none then typeError "Only generic type aliases are subscriptable"
    mkAlias v a[0]!
  regS typeAliasT "__or__" "other, /" fun v a => do if ← unionable a[0]! then unionOf v a[0]! else return .notImpl
  regS typeAliasT "__ror__" "other, /" fun v a => do if ← unionable a[0]! then unionOf a[0]! v else return .notImpl
  intrHook.set fun op a => do
    let x := a[0]?.getD .none
    match op with
    | .typeVar =>
      let f := opt a 1
      let isCons ← truthy (opt a 2)
      let t : TVar := { name := x, infer := true }
      withMod (← mkInst typeVarT (if f matches .none then t else if isCons then { t with lazyCons := f } else { t with lazyBound := f }))
    | .paramSpec => withMod (← mkInst paramSpecT ({ name := x, infer := true } : TVar))
    | .typeVarTuple => withMod (← mkInst typeVarTupleT ({ name := x } : TVar))
    | .typeAlias => mkInst typeAliasT ({ name := x, params := a[1]!, compute := a[2]!, module := ← callerMod } : TAlias)
    | .genericBase =>
      let ps ← match x with
        | .tuple ps => ps.mapM fun p => do if isCls (typeOf p) typeVarTupleT then getitem (← getattr (← importModule "typing") "Unpack") p else return p
        | p => pure #[p]
      callTyping "_GenericAlias" #[genericT, .tuple ps]
    | _ => return .none
  defMod "_typing" do
    return [("TypeVar", typeVarT), ("ParamSpec", paramSpecT), ("TypeVarTuple", typeVarTupleT), ("ParamSpecArgs", paramArgsT), ("ParamSpecKwargs", paramKwargsT),
      ("Generic", genericT), ("TypeAliasType", typeAliasT), ← fnS "_typing" "_idfunc" "x, /" fun a => return a[0]!]

  -- mapping proxies
  let pv := unproxied
  regNew mproxyT "mapping" fun _ a => do
    let ok ← match a[0]!.prim with
      | .dict _ | .mproxy _ => pure true
      | .list _ | .tuple _ => pure false
      | _ => pure (← special a[0]! "__getitem__").isSome
    if !ok then typeError s!"mappingproxy() argument must be a mapping, not {← typeName a[0]!}"
    return .mproxy a[0]!
  for n in ["keys", "values", "items", "copy"] do regS mproxyT n "" fun v _ => callMeth (pv v) n #[]
  regS mproxyT "get" "key, default=, /" fun v a => callMeth (pv v) "get" #[a[0]!, dUnb a[1]! .none]
  regS mproxyT "__getitem__" "key, /" fun v a => getitem (pv v) a[0]!
  regS mproxyT "__contains__" "key, /" fun v a => return .bool (← contains (pv v) a[0]!)
  regS mproxyT "__len__" "" fun v _ => return .int (← pyLen (pv v))
  regS mproxyT "__iter__" "" fun v _ => getIter (pv v)
  regS mproxyT "__reversed__" "" fun v _ => callMeth (pv v) "__reversed__" #[]
  regS mproxyT "__hash__" "" fun v _ => return .int (← hashV (pv v)).toInt64.toInt
  regS mproxyT "__str__" "" fun v _ => return .str (← strV (pv v))
  regS mproxyT "__repr__" "" fun v _ => return .str (← reprV v)
  regS mproxyT "__or__" "other, /" fun v a => binop .bitOr (pv v) (pv a[0]!)
  regS mproxyT "__ror__" "other, /" fun v a => binop .bitOr (pv a[0]!) (pv v)
  regS mproxyT "__ior__" "other, /" fun v a => do typeError s!"'|=' is not supported by {← typeName v}; use '|' instead" |> fun x => (let _ := a; x)
  -- CPython looks through one proxy at a time
  for (n, op) in cmpOps do
    regS mproxyT n "other, /" fun v a => recurse (units := proxies v + proxies a[0]!) " in comparison" (compareOp op (pv v) (pv a[0]!))
  regClass mproxyT "__class_getitem__" fun a _ => mkAlias a[0]! a[1]!

  -- simple namespaces
  let nd (v : Value) : M U := do match v with | .obj _ d _ => return d | _ => typeError "expected a namespace"
  regStatic simpleNsT "__new__" fun a _ => newObj a[0]! .unbound
  reg simpleNsT "__init__" fun a kw => do
    if a.size > 1 then typeError "no positional arguments expected"
    let d ← nd a[0]!
    for (k, v) in kw do dictSetR d (← argKey k) v
    return .none
  regGet simpleNsT "__dict__" (fun v => return .dict (← nd v)) none true
  regS simpleNsT "__repr__" "" fun v _ => do
    let c := typeOf v
    let n ← if isCls c simpleNsT then pure "namespace" else clsName c
    let s ← withReprGuard v (n ++ "(...)") do
      let mut out := []
      for (k, x) in (← rdDict (← nd v)).items do
        if let .str k := k.prim then if !k.isEmpty then out := s!"{k}={← reprV x}" :: out
      return s!"{n}({", ".intercalate out.reverse})"
    return .str s
  for (n, op) in cmpOps do
    regS simpleNsT n "other, /" fun v a => do
      if !(← isSubclassRaw (typeOf a[0]!) simpleNsT) then return .notImpl
      recurse " in comparison" do compareOp op (.dict (← mkU { (← rdDict (← nd v)) with slots := #[] })) (.dict (← mkU { (← rdDict (← nd a[0]!)) with slots := #[] }))
  regV simpleNsT "__hash__" .none
  regS simpleNsT "__reduce__" "" fun v _ => do return .tuple #[typeOf v, .tuple #[], .dict (← nd v)]

initialize initGeneric

end LeanPython.VM
