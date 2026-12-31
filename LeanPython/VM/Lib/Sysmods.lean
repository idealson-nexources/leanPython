/- `_abc`, `_warnings`, `_weakref`, `_thread`, `_imp`, `_string`, `gc`, `atexit`, `_stat`, `_contextvars`. -/
import Std.Data.HashSet
import LeanPython.VM.Ffi
import LeanPython.VM.Lib.Consts
set_option autoImplicit false

namespace LeanPython.VM
open Ffi
open LeanPython.AST (BinOp CmpOp UnaryOp)

-- ============================================================
-- Abstract base classes
-- ============================================================

initialize unraisT : Value ← mkStructSeq "builtins" "UnraisableHookArgs" ["exc_type", "exc_value", "exc_traceback", "err_msg", "object"] 5

structure AbcData where
  registry : PSet := PSet.empty
  cache : PSet := PSet.empty
  neg : PSet := PSet.empty
  ver : Nat := 0
instance : Nonempty AbcData := ⟨{}⟩

initialize abcDataT : Value ← mkCls "_abc" "_abc_data"
initialize abcCounter : Cell Nat ← mkCell 0

/-- Collections of the first generation asked for since the last one of the second, of the second since the last of the third. -/
initialize gcSince : Cell (Nat × Nat) ← mkCell (0, 0)
/-- Collections asked for by generation, and cells they freed. -/
initialize gcAsked : Cell (Array (Nat × Nat × Nat)) ← mkCell (Array.replicate 3 (0, 0, 0))

/-- The containers that modules and running frames lead to, and those that only C code may know. -/
def liveObjects : M (Array Value) := do
  let mut roots := (← rdDict sysModules).items.map (·.2)
  let mut fr := ← curFrame.get
  repeat
    let some f := fr | break
    roots := (roots ++ (← f.locals.get)).push f.code.self
    fr := f.back
  -- these first, as they were made: programs sort of rely on this (gevent prints its greenlets so)
  roots := (← (← blocksOfC.get)) ++ roots
  let kind ← gcClass.get
  (← reachable roots).filterM fun v => do match v with
    | .int _ | .float _ | .str _ | .wide _ | .bytes _ | .none | .bool _ | .complex .. | .ellipsis | .notImpl | .unbound | .tuple #[] => return false
    -- types of C say whether the collector knows their objects
    | .obj (.cls r) .. => return (← kind r) != some false
    | _ => return true

/-- `c._abc_impl`, when the metaclass takes no part in that; `unbound` for the others. -/
def abcImpl (c : Value) : BaseIO Value := do
  let n : Nm := "_abc_impl"
  let .cls r := c | return .unbound
  let .cls mr ← typeOfM c | return .unbound
  if (← clsKind mr) &&& 1 == 1 then return .unbound
  let .unbound ← mroStr mr n.h n.s | return .unbound
  let d ← mroStr r n.h n.s
  return if isCls (typeOf d) abcDataT then d else .unbound
def abcData (c : Value) : M (Cell AbcData) := do
  let d ← abcImpl c
  if !(d matches .unbound) then return ← payload AbcData d
  let d ← getattr c "_abc_impl"
  if !isCls (typeOf d) abcDataT then typeError "_abc_impl is set to a wrong type"
  payload AbcData d
def wref (c : Value) : M Value := mkWeak weakT c .none 1
/-- Is there a reference to `c` in a set of references: what `ref(c) in s` says. No reference is made for that in the usual case. -/
def inSet (s : PSet) (c : Value) : M Bool := do
  if s.used == 0 then return false
  let general : M Bool := do setHas s (← wref c)
  let .cls r := c | general
  let some g := (← rdCls r).guard | general
  let key ← g.key
  let (found, _) ← s.locate (← hashV c) c fun k _ => do
    let .weak w := k.prim | return false
    let w ← (w.ref WeakData).get
    return w.alive && w.key == key
  if found then return true
  -- a class may be equal to others
  match ← lookupMro (← typeOfM c) "__eq__" with
  | some (.bi ..) => return false
  | _ => general
/-- `x.__class__`. -/
def classOf (x : Value) : M Value := do
  let n : Nm := "__class__"
  if !(x matches .super ..) then
    let t ← typeOfM x
    if let .cls r := t then if (← clsKind r) &&& 1 == 0 then
      if let .desc _ a ← mroStr r n.h n.s then if let .cls o := objectT then if let .desc _ b ← mroStr o n.h n.s then if a.addr == b.addr then return t
  getattr x n
/-- Add a class, dropping dead references from time to time. -/
def addTo (s : PSet) (c : Value) : M PSet := do setAdd s (← wref c)
def liveRefs (s : PSet) : M (Array Value) := do
  let mut out := #[]
  for e in s.live do if let .weak w := e.k.prim then if let some v ← weakGet (← (w.ref WeakData).get) then out := out.push v
  return out

def isAbstract (v : Value) : M Bool := do
  askRoom
  match v with
  | .func _ | .bi .. | .int _ | .str _ | .wide _ | .none => if let .func _ := v then pure () else return false
  | _ => pure ()
  match ← tryAttr v "__isabstractmethod__" with | some b => truthy b | none => return false

def abcInit (c : Value) : M Value := do
  let mut abs := PSet.empty
  for kv in ← toArr (← callMeth (← getattr c "__dict__") "items" #[]) do
    if let .tuple #[k, v] := kv then if ← isAbstract v then abs ← setAdd abs k
  let .tuple bases ← getattr c "__bases__" | typeError "__bases__ is not tuple"
  for b in bases do
    if let some m ← tryAttr b "__abstractmethods__" then
      for k in ← toArr m do
        if let some v ← tryAttr c (← strArg k "name") then if ← isAbstract v then abs ← setAdd abs k
  setattr c "__abstractmethods__" (.fset (← mkU abs))
  setattr c "_abc_impl" (← mkInst abcDataT ({} : AbcData))
  if let .cls r := c then
    let cd ← rdCls r
    if let some f := (← rdDict cd.ns).getStr? "__abc_tpflags__" then
      if let .int n := f then
        if n.toNat &&& 0x60 == 0x60 then typeError "__abc_tpflags__ cannot be both Py_TPFLAGS_SEQUENCE and Py_TPFLAGS_MAPPING"
        modCls r ({ · with seqMap := (n.toNat >>> 5) &&& 3 })
      modDict cd.ns (·.eraseStr "__abc_tpflags__")
  return .none

partial def setSeqMap (c : Value) (f : Nat) : BaseIO Unit := do
  if let .cls r := c then
    let d ← rdCls r
    if d.builtin || d.seqMap == f then return
    modCls r ({ · with seqMap := f })
    for s in ← subclassesOf r do setSeqMap s f

def abcSubclass (self sub : Value) : M Bool := do
  let .cls sr := sub | typeError "issubclass() arg 1 must be a class"
  let d ← abcData self
  if ← inSet (← d.get).cache sub then return true
  let cnt ← abcCounter.get
  if (← d.get).ver < cnt then d.modify ({ · with neg := PSet.empty, ver := cnt })
  else if ← inSet (← d.get).neg sub then return false
  let yes : M Bool := do let s ← addTo (← d.get).cache sub; d.modify ({ · with cache := s }); return true
  let no : M Bool := do let s ← addTo (← d.get).neg sub; d.modify ({ · with neg := s }); return false
  match ← callMeth self "__subclasshook__" #[sub] with
  | .bool true => return ← yes
  | .bool false => return ← no
  | .notImpl => pure ()
  | _ => raise "AssertionError" "__subclasshook__ must return either False, True, or NotImplemented"
  if ← self.isIn (← rdCls sr).mro then return ← yes
  if ← inSet (← d.get).registry sub then return ← yes
  for r in ← liveRefs (← d.get).registry do if ← isSubclass sub r then return ← yes
  let subs ← callMeth self "__subclasses__" #[]
  if !(subs matches .list _) then typeError "__subclasses__() must return a list"
  for s in ← toArr subs do if ← isSubclass sub s then return ← yes
  no

def initAbc : BaseIO Unit := do
  for (t, k) in [(listT, 1), (tupleT, 1), (mviewT, 1), (rangeT, 1), (dictT, 2), (mproxyT, 2)] do
    let rec go (fuel : Nat) (t : Value) : BaseIO Unit := do
      if let .cls r := t then
        modCls r ({ · with seqMap := k })
        if let fuel + 1 := fuel then for s in ← subclassesOf r do go fuel s
    go 9 t
  defMod "_abc" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_abc" n sig g
    return [("_abc_data", abcDataT),
      ← f "get_cache_token" "" fun _ => return .int (← abcCounter.get),
      ← f "_abc_init" "self, /" fun a => abcInit a[0]!,
      ← f "_abc_register" "self, subclass, /" fun a => do
        let (self, sub) := (a[0]!, a[1]!)
        if !(sub matches .cls _) then typeError "Can only register classes"
        if ← isSubclass sub self then return sub
        if ← isSubclass self sub then raise "RuntimeError" "Refusing to create an inheritance cycle"
        let d ← abcData self
        let s ← addTo (← d.get).registry sub
        d.modify ({ · with registry := s })
        abcCounter.modify (· + 1)
        if let .cls r := self then
          let k := (← rdCls r).seqMap
          if k != 0 then setSeqMap sub k
        return sub,
      ← f "_abc_instancecheck" "self, instance, /" fun a => do
        let (self, x) := (a[0]!, a[1]!)
        let sub ← classOf x
        let d ← abcData self
        if ← inSet (← d.get).cache sub then return .bool true
        let t ← typeOfM x
        if (← t.is sub) then
          if (← d.get).ver == (← abcCounter.get) then if ← inSet (← d.get).neg sub then return .bool false
          return ← callMeth self "__subclasscheck__" #[sub]
        let r ← callMeth self "__subclasscheck__" #[sub]
        if ← truthy r then return r
        callMeth self "__subclasscheck__" #[t],
      ← f "_abc_subclasscheck" "self, subclass, /" fun a => return .bool (← abcSubclass a[0]! a[1]!),
      ← f "_get_dump" "self, /" fun a => do
        let d ← (← abcData a[0]!).get
        return .tuple #[.set (← mkU d.registry), .set (← mkU d.cache), .set (← mkU d.neg), .int d.ver],
      ← f "_reset_registry" "self, /" fun a => do (← abcData a[0]!).modify ({ · with registry := PSet.empty }); return .none,
      ← f "_reset_caches" "self, /" fun a => do (← abcData a[0]!).modify ({ · with cache := PSet.empty, neg := PSet.empty }); return .none]

-- ============================================================
-- Warnings
-- ============================================================

initialize warnFilters : Cell Value ← mkCell .none
initialize warnOnce : Cell Value ← mkCell .none
initialize warnDefault : Cell Value ← mkCell (.lit "default")
initialize warnVersion : Cell Nat ← mkCell 0

/-- Attribute of the module `warnings`, if it is loaded (or loadable, on request). -/
def warnAttr (n : String) (load : Bool := false) : M (Option Value) := do
  let m ← if load then (try some <$> importModule "warnings" catch _ => pure none) else pure ((← rdDict sysModules).getStr? "warnings")
  match m with | some m => tryAttr m n | none => return none

def warnMatch (f arg : Value) : M Bool := do
  match f with
  | .none => return true
  | .str _ | .wide _ => eqv f arg
  | _ => truthy (← callMeth f "match" #[arg])

def warnFilter (cat text : Value) (line : Int) (mod : Value) : M (Value × Value) := do
  if let some f ← warnAttr "filters" then warnFilters.set f
  let .list r ← warnFilters.get | valueError "_warnings.filters must be a list"
  let mut i := 0
  while Nat.blt i (← rdList r).size do
    let it := (← rdList r)[i]!
    let .tuple #[action, msg, c, m, ln] := it.prim | valueError s!"_warnings.filters item {i} isn't a 5-tuple"
    if !(action matches .str _ | .wide _) then typeError s!"action must be a string, not '{← typeName action}'"
    let okM ← warnMatch msg text
    let okMod ← warnMatch m mod
    let sub ← isSubclass cat c
    let l ← index ln
    if okM && sub && okMod && (l == 0 || l == line) then return (action, it)
    i := i + 1
  if let some d ← warnAttr "defaultaction" then
    if !(d.prim matches .str _ | .wide _) then typeError s!"_warnings.defaultaction must be a string, not '{← typeName d}'"
    warnDefault.set d
  return (← warnDefault.get, .none)

def alreadyWarned (reg key : Value) (set : Bool) : M Bool := do
  let .dict r := reg.prim | return false
  let v := (← rdDict r).getStr? "version"
  let cur ← warnVersion.get
  if (match v with | some (.int n) => n == (cur : Int) | _ => false) then
    if let some x ← dictGet? (← rdDict r) key then if ← truthy x then return true
  else
    modDict r fun d => { Dict.empty with slots := d.slots, guard := d.guard, fwd := d.fwd }
    dictSetR r (.lit "version") (.int cur)
  if set then dictSetR r key (.bool true)
  return false

/-- Line of a source file, empty when it cannot be read. -/
def readSrcLine (file : String) (line : Int) : BaseIO String := do
  match ← (IO.FS.readBinFile file).toBaseIO with
  | .ok b => return (((String.fromUTF8? b).getD "").splitOn "\n")[line.toNat - 1]?.getD ""
  | .error _ => return ""

def showWarn (cat text msg file : Value) (line : Int) (srcLine source : Value) : M Unit := do
  match ← warnAttr "_showwarnmsg" (load := !(source matches .none | .unbound)) with
  | some f =>
    if !(← isCallable f) then typeError "warnings._showwarnmsg() must be set to a callable"
    let some c ← warnAttr "WarningMessage" | raise "RuntimeError" "unable to get warnings.WarningMessage"
    discard <| call f #[← call c #[msg, cat, file, .int line, .none, .none, dUnb source .none]]
  | none =>
    try
      let some sys := (← rdDict sysModules).getStr? "sys" | return
      let some err ← tryAttr sys "stderr" | return
      if err matches .none then return
      let mut s := s!"{← strV file}:{line}: {← strV (← getattr cat "__name__")}: {← strV text}\n"
      let l ← match srcLine with
        | .str l | .wide l => pure l
        | _ => match file with | .str f | .wide f => readSrcLine f line | _ => pure ""
      if !l.trimAscii.toString.isEmpty then s := s ++ "  " ++ l.trimAscii.toString ++ "\n"
      discard <| callMeth err "write" #[mkText s]
    catch _ => pure ()

def warnExplicit (cat msg file : Value) (line : Int) (mod reg srcLine source : Value) : M Value := do
  if mod matches .none then return .none
  if !(reg matches .none | .unbound) && !(reg.prim matches .dict _) then typeError "'registry' must be a dict or None"
  let mod := match mod, file with
    | .unbound, .str f | .unbound, .wide f => if f.isEmpty then Value.lit "<unknown>" else mkText (if f.endsWith ".py" then (f.dropEnd 3).toString else f)
    | .unbound, _ => file
    | m, _ => m
  let isW ← isInstance msg (excT "Warning")
  let (text, cat, msg) ← if isW then pure (mkText (← strV msg), typeOf msg, msg) else do pure (msg, cat, ← call cat #[msg])
  let key := Value.tuple #[text, cat, .int line]
  let hasReg := reg.prim matches .dict _
  if hasReg then if ← alreadyWarned reg key false then return .none
  let (action, item) ← warnFilter cat text line mod
  let act ← strV action
  if act == "error" then throw msg
  if act == "ignore" then return .none
  let mut done := false
  if act != "always" then
    if hasReg then setitem reg key (.bool true)
    if act == "once" then
      let r ← if hasReg then pure reg else do
        if let some r ← warnAttr "onceregistry" then
          if !(r.prim matches .dict _) then typeError s!"_warnings.onceregistry must be a dict, not '{← typeName r}'"
          warnOnce.set r
        warnOnce.get
      done ← alreadyWarned r (.tuple #[text, cat]) true
    else if act == "module" then
      if hasReg then done ← alreadyWarned reg (.tuple #[text, cat]) true
    else if act != "default" then
      raise "RuntimeError" s!"Unrecognized action ({← reprV action}) in warnings.filters:\n {← reprV item}"
  if !done then showWarn cat text msg file line srcLine source
  return .none

/-- Issue a warning on behalf of the function `level` calls above. -/
def doWarn (msg cat : Value) (level : Int) (source : Value) (skip : Array String := #[]) : M Value := do
  let fileOf (f : Frame) : String := f.code.info.file
  let internal (s : String) : Bool := (s.splitOn "importlib").length > 1 && (s.splitOn "_bootstrap").length > 1
  let mut f ← curFrame.get
  let mut n := level
  if level ≤ 0 || f.any (fun f => internal (fileOf f)) then
    n := n - 1
    while n > 0 && f.isSome do
      f := f.bind (·.back)
      n := n - 1
  else
    n := n - 1
    while n > 0 && f.isSome do
      f := f.bind (·.back)
      while f.any (fun f => internal (fileOf f) || skip.any fun p => (fileOf f).startsWith p) do f := f.bind (·.back)
      n := n - 1
  let (globals, file, line) ← match f with
    | none => do
      let g ← match (← rdDict sysModules).getStr? "sys" with | some (.module d) => pure d | _ => mkU Dict.empty
      pure (g, "sys", 1)
    | some fr => pure (fr.globals, fileOf fr, ← frameLine fr)
  let reg ← match (← rdDict globals).getStr? "__warningregistry__" with
    | some r => pure r
    | none => do
      let r := Value.dict (← mkU Dict.empty)
      dictSetR globals (.lit "__warningregistry__") r
      pure r
  let mod := match (← rdDict globals).getStr? "__name__" with | some .none => Value.none | some (.str s) | some (.wide s) => mkText s | _ => .lit "<string>"
  warnExplicit cat msg (mkText file) line mod reg .unbound source
where
  frameLine (f : Frame) : M Int := do
    match ← tryAttr (← frameObj f) "f_lineno" with | some (.int n) => return n | _ => return 1

/-- The filters that an interpreter begins with. -/
def firstFilters : BaseIO Value :=
  let flt (cat act : String) (mod : Value := .none) : Value := .tuple #[mkText act, .none, excT cat, mod, .int 0]
  mkList #[flt "DeprecationWarning" "default" (.lit "__main__"), flt "DeprecationWarning" "ignore", flt "PendingDeprecationWarning" "ignore",
    flt "ImportWarning" "ignore", flt "ResourceWarning" "ignore"]

def initWarnings : BaseIO Unit := do
  warnFilters.set (← firstFilters)
  warnOnce.set (← mkDict Dict.empty)
  warnHook.set fun cat m level => do discard <| doWarn (mkText m) (excT cat) level .none
  warnAtHook.set fun cat m file line => do
    let (cat, m) := match ["SyntaxWarning", "DeprecationWarning"].find? fun c => m.startsWith (c ++ ": ") with
      | some c => (c, (m.drop (c.length + 2)).toString)
      | none => (cat, m)
    discard <| warnExplicit (excT cat) (mkText m) (mkText file) line .unbound .none .unbound .none
  unraisableHook.set fun e msg what => do
    let act : M Unit := do
      let some sys := (← rdDict sysModules).getStr? "sys" | return
      let mk (e : Value) (msg : String) (what : Value) : M Value := do
        let mut tb := (← tryAttr e "__traceback__").getD .none
        if tb matches .none then
          if let some fr ← curFrame.get then
            tb ← mkObj tracebackT (.opq (← mkU ({ frame := ← keptFrame fr, pos := ← curPos.get, next := .none } : TbData)))
            try setattr e "__traceback__" tb catch _ => pure ()
        structSeq unraisT 5 #[typeOf e, e, tb, (if msg == "Exception ignored in: " then .none else mkText msg), what]
      let usual (args : Value) : M Unit := do
        if let some h := (← rdDict sysD).getStr? "__unraisablehook__" then discard <| call h #[args]
      let args ← mk e msg what
      match ← tryAttr sys "unraisablehook" with
      | none | some .none =>
        usual args
      | some h =>
        match ← (audit "sys.unraisablehook" #[h, args]).toBaseIO with
        | .error e => usual (← mk e "Exception ignored in audit hook" .none)
        | .ok _ =>
          if let .error e ← (call h #[args]).toBaseIO then usual (← mk e "Exception ignored in sys.unraisablehook" h)
    match ← act.toBaseIO with | _ => pure ()
  defMod "_warnings" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_warnings" n sig g
    let category (msg cat : Value) : M Value := do
      if ← isInstance msg (excT "Warning") then return typeOf msg
      let c := if cat matches .none | .unbound then excT "UserWarning" else cat
      let ok ← if c matches .cls _ then isSubclass c (excT "Warning") else pure false
      if !ok then typeError s!"category must be a Warning subclass, not '{← typeName c}'"
      return c
    return [("filters", ← warnFilters.get), ("_defaultaction", ← warnDefault.get), ("_onceregistry", ← warnOnce.get),
      ← f "_filters_mutated" "" fun _ => do warnVersion.modify (· + 1); return .none,
      ← f "warn" "message, category=, stacklevel=, source=, *, skip_file_prefixes=" fun a => do
        let cat ← category a[0]! a[1]!
        let mut lvl ← match a[2]! with | .unbound => pure 1 | v => ssize v
        let skip ← match a[4]! with
          | .unbound => pure #[]
          | v => match v.prim with
            | .tuple t => t.mapM fun
              | .str s | .wide s => return s
              | x => do typeError s!"Found non-str '{← typeName x}' in skip_file_prefixes."
            | _ => typeError s!"warn() argument 'skip_file_prefixes' must be tuple, not {← typeName v}"
        if !skip.isEmpty then lvl := max lvl 2
        doWarn a[0]! cat lvl (dUnb a[3]! .none) skip,
      ← f "warn_explicit" "message, category, filename, lineno, module=, registry=, module_globals=, source=" fun a => do
        let file ← match a[2]!.prim with | .str s | .wide s => pure s | _ => typeError s!"warn_explicit() argument 'filename' must be str, not {← typeName a[2]!}"
        let srcL ← match a[6]! with
          | .unbound | .none => pure Value.unbound
          | g => do
            let .dict gd := g.prim | typeError s!"module_globals must be a dict, not '{← typeName g}'"
            let l ← call (← getattr (← importModule "importlib._bootstrap_external") "_bless_my_loader") #[g]
            match (← rdDict gd).getStr? "__name__" with
            | some n => match ← tryAttr l "get_source" with
              | some gs => match ← call gs #[n] with
                | .str s | .wide s => pure ((s.splitOn "\n")[(← index a[3]!).toNat - 1]? |>.map mkText |>.getD .unbound)
                | _ => pure .unbound
              | none => pure .unbound
            | none => pure .unbound
        warnExplicit a[1]! a[0]! (mkText file) (← cInt a[3]!) a[4]! (dUnb a[5]! .none) srcL (dUnb a[7]! .none)]

-- ============================================================
-- Weak references
-- ============================================================

initialize proxyT : Value ← mkCls "weakref" "ProxyType" (final := true)
initialize callProxyT : Value ← mkCls "weakref" "CallableProxyType" (final := true)

def weakRefsOf (v : Value) : M (Array Value) := do
  if !(← canWeak v) then return #[]
  let w ← weakOf v
  if !w.alive then return #[]
  let mut out := #[]
  for r in ← weakList w.key do
    let d ← (r.ref WeakData).get
    if d.alive then out := out.push (← weakSelf d r)
  return out
where
  canWeak (v : Value) : M Bool := do try discard <| weakOf v; return true catch _ => return false

/-- Referent of a proxy. -/
def proxied (v : Value) : M Value := do
  match v with
  | .obj c _ (.weak u) =>
    if isCls c proxyT || isCls c callProxyT then
      match ← weakGet (← (u.ref WeakData).get) with
      | none => raise "ReferenceError" "weakly-referenced object no longer exists"
      | some x => return x
    else return v
  | v => return v

def initWeakref : BaseIO Unit := do
  for t in [proxyT, callProxyT] do
    if let .cls r := t then modCls r ({ · with hasGetattribute := true, hasSetattr := true })
    regNoNew [t]
    regS t "__getattribute__" "name, /" fun v a => do getattr (← proxied v) (← strArg a[0]! "attribute name")
    regS t "__setattr__" "name, value, /" fun v a => do setattr (← proxied v) (← strArg a[0]! "attribute name") a[1]!; return .none
    regS t "__delattr__" "name, /" fun v a => do discard <| call (← getattr (.module builtinsD) "delattr") #[← proxied v, a[0]!]; return .none
    regS t "__str__" "" fun v _ => do return mkText (← strV (← proxied v))
    regS t "__repr__" "" fun v _ => do
      try
        let x ← proxied v
        return mkText s!"<weakproxy at {← addrText v} to {← typeName x} at {← idText x}>"
      catch _ => return mkText s!"<weakproxy at {← addrText v} to NoneType at 0x0>"
    regS t "__bool__" "" fun v _ => do return .bool (← truthy (← proxied v))
    regS t "__len__" "" fun v _ => do return .int (← pyLen (← proxied v))
    regS t "__iter__" "" fun v _ => do getIter (← proxied v)
    regS t "__next__" "" fun v _ => do
      let x ← proxied v
      if (← special x "__next__").isNone then typeError "Weakref proxy referenced a non-iterator '{}' object" |> fun (_ : M Value) => do typeError s!"Weakref proxy referenced a non-iterator '{← typeName x}' object"
      callMeth x "__next__" #[]
    regS t "__getitem__" "key, /" fun v a => do getitem (← proxied v) a[0]!
    if (isCls t proxyT) then regS t "__reversed__" "" fun v _ => do callMeth (← proxied v) "__reversed__" #[]
    regS t "__setitem__" "key, value, /" fun v a => do setitem (← proxied v) a[0]! a[1]!; return .none
    regS t "__delitem__" "key, /" fun v a => do delitem (← proxied v) a[0]!; return .none
    regS t "__contains__" "key, /" fun v a => do return .bool (← contains (← proxied v) a[0]!)
    if (isCls t proxyT) then regS t "__bytes__" "" fun v _ => do callMeth (← proxied v) "__bytes__" #[]
    regV t "__hash__" .none
    for n in ["__int__", "__float__", "__index__"] do regS t n "" fun v _ => do callMeth (← proxied v) n #[]
    for (n, op) in cmpOps do regS t n "other, /" fun v a => do compareOp op (← proxied v) (← proxied a[0]!)
    for (n, op) in [("neg", UnaryOp.uSub), ("pos", .uAdd), ("invert", .invert)] do regS t s!"__{n}__" "" fun v _ => do unop op (← proxied v)
    regS t "__abs__" "" fun v _ => do callMeth (← proxied v) "__abs__" #[]
    for (n, op) in [("add", BinOp.add), ("sub", .sub), ("mul", .mult), ("matmul", .matMult), ("truediv", .div), ("floordiv", .floorDiv), ("mod", .mod),
        ("pow", .pow), ("lshift", .lShift), ("rshift", .rShift), ("and", .bitAnd), ("or", .bitOr), ("xor", .bitXor)] do
      regS t s!"__{n}__" "other, /" fun v a => do binop op (← proxied v) (← proxied a[0]!)
      regS t s!"__r{n}__" "other, /" fun v a => do binop op (← proxied a[0]!) (← proxied v)
      regS t s!"__i{n}__" "other, /" fun v a => do augment op (← proxied v) (← proxied a[0]!)
    for (n, turn) in [("__divmod__", false), ("__rdivmod__", true)] do regS t n "other, /" fun v a => do
      let (x, y) := (← proxied v, ← proxied a[0]!)
      call (← getattr (.module builtinsD) "divmod") (if turn then #[y, x] else #[x, y])
  reg callProxyT "__call__" fun a kw => do callKw (← proxied a[0]!) (a.extract 1 a.size) kw
  defMod "_weakref" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "_weakref" n sig g
    return [("ref", weakT), ("ReferenceType", weakT), ("ProxyType", proxyT), ("CallableProxyType", callProxyT),
      ← f "getweakrefcount" "object, /" fun a => return .int (← weakRefsOf a[0]!).size,
      ← f "getweakrefs" "object, /" fun a => do mkList (← weakRefsOf a[0]!),
      ← f "proxy" "object, callback=, /" fun a => do
        let cb := dUnb a[1]! .none
        mkWeak (if ← isCallable a[0]! then callProxyT else proxyT) a[0]! cb (if cb matches .none then 2 else 0),
      ← f "_remove_dead_weakref" "dct, key, /" fun a => do
        let .dict d := a[0]!.prim | typeError "expected a dict"
        if let some w ← dictGet? (← rdDict d) a[1]! then
          if let .weak c := w.prim then if (← weakGet (← (c.ref WeakData).get)).isNone then discard <| dictDel d a[1]!
        return .none]

-- ============================================================
-- Small modules
-- ============================================================

initialize contextT : Value ← mkCls "_contextvars" "Context" (weak := true) (final := true)
initialize contextVarT : Value ← mkCls "_contextvars" "ContextVar" (final := true)
initialize ctxTokenT : Value ← mkCls "_contextvars" "Token" (final := true)

/-- Values of a context (keyed by variable) and whether it is entered. -/
structure Ctx where
  vars : Dict := Dict.empty
  /-- The numbers of the decimal context that `vars` give, once they were looked for. -/
  decimal : Option U := none
  prev : Option Value := none
  entered : Bool := false
instance : Nonempty Ctx := ⟨{}⟩
initialize curCtx : Cell Value ← do mkCell (← mkInst0 contextT ({} : Ctx))
/-- What the C API last knew of `curCtx`, 0 when it may have changed. -/
initialize ctxSeen : Cell USize ← mkCell 0
structure CVar where
  name : Value
  default : Value
instance : Nonempty CVar := ⟨⟨.none, .none⟩⟩
structure CTok where
  ctx : Value
  var : Value
  old : Value
  used : Bool := false
instance : Nonempty CTok := ⟨⟨.none, .none, .none, false⟩⟩
initialize ctxMissing : Value ← do mkObj (← mkCls "Token" "MISSING") .unbound

def ctxData (v : Value) : M (Cell Ctx) := do
  if !isCls (typeOf v) contextT then typeError "an instance of Context was expected"
  payload Ctx v
/-- Value of a context variable in the current context. -/
def cvarGet? (v : Value) : M (Option Value) := do dictGet? (← (← ctxData (← curCtx.get)).get).vars v
def cvarSet (v x : Value) : M Unit := do
  ctxSeen.set 0
  let c ← ctxData (← curCtx.get)
  let r ← mkU (← c.get).vars
  if x matches .unbound then discard <| dictDel r v else dictSetR r v x
  let d ← rdDict r
  c.modify ({ · with vars := d, decimal := none })

def initContext : BaseIO Unit := do
  let cd := ctxData
  let vd (v : Value) : M CVar := do
    if !isCls (typeOf v) contextVarT then typeError "an instance of ContextVar was expected"
    (← payload CVar v).get
  if let .obj c _ _ := ctxMissing then regS c "__repr__" "" fun _ _ => return .lit "<Token.MISSING>"
  regStatic contextT "__new__" fun a kw => do
    if a.size != 1 || !kw.isEmpty then typeError "Context() does not accept any arguments"
    mkInst a[0]! ({} : Ctx)
  let copy (v : Value) : M Value := do let c ← (← cd v).get; mkInst contextT ({ vars := c.vars.copy } : Ctx)
  regS contextT "copy" "" fun v _ => copy v
  reg contextT "run" fun a kw => do
    if a.size < 2 then typeError "run() missing 1 required positional argument"
    let c ← cd a[0]!
    if (← c.get).entered then raise "RuntimeError" s!"cannot enter context: {← reprV a[0]!} is already entered"
    let old ← curCtx.get
    c.modify ({ · with entered := true })
    curCtx.set a[0]!
    let fin : M Unit := do curCtx.set old; c.modify ({ · with entered := false })
    try
      let r ← callKw a[1]! (a.extract 2 a.size) kw
      fin
      return r
    catch e => fin; throw e
  let key (v : Value) : M Value := do
    if !isCls (typeOf v) contextVarT then typeError s!"a ContextVar key was expected, got {← reprV v}"
    return v
  regS contextT "__getitem__" "key, /" fun v a => do
    match ← dictGet? (← (← cd v).get).vars (← key a[0]!) with | some x => return x | none => keyError a[0]!
  regS contextT "__contains__" "key, /" fun v a => do return .bool (← dictGet? (← (← cd v).get).vars (← key a[0]!)).isSome
  regS contextT "get" "key, default=, /" fun v a => do return (← dictGet? (← (← cd v).get).vars (← key a[0]!)).getD (dUnb a[1]! .none)
  regS contextT "__len__" "" fun v _ => return .int (← (← cd v).get).vars.live
  regS contextT "__iter__" "" fun v _ => do getIter (.tuple (← (← cd v).get).vars.keys)
  regS contextT "keys" "" fun v _ => do callMeth (.dict (← mkU (← (← cd v).get).vars)) "keys" #[]
  regS contextT "values" "" fun v _ => do callMeth (.dict (← mkU (← (← cd v).get).vars)) "values" #[]
  regS contextT "items" "" fun v _ => do callMeth (.dict (← mkU (← (← cd v).get).vars)) "items" #[]
  regS contextT "__eq__" "other, /" fun v a => do
    if !isCls (typeOf a[0]!) contextT then return .notImpl
    return .bool (← dictEq (← mkU (← (← cd v).get).vars) (← mkU (← (← cd a[0]!).get).vars))
  regV contextT "__hash__" .none
  regStatic contextVarT "__new__" fun a kw => do
    if a.size != 2 then typeError s!"ContextVar() takes exactly 1 positional argument ({a.size - 1} given)"
    let b ← bindSig "ContextVar" "ContextVar" (parseSig "name, *, default=") (a.extract 1 a.size) kw
    if !(b[0]!.prim matches .str _ | .wide _) then typeError "context variable name must be a str"
    discard <| hashV b[0]!
    mkInst contextVarT ({ name := b[0]!, default := b[1]! } : CVar)
  regGet contextVarT "name" (fun v => return (← vd v).name) none true
  regClass contextVarT "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  regClass ctxTokenT "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  regS contextVarT "get" "default=, /" fun v a => do
    if let some x ← cvarGet? v then return x
    if !(a[0]! matches .unbound) then return a[0]!
    let d := (← vd v).default
    if d matches .unbound then raise "LookupError" "" |> fun (_ : M Value) => do throw (← mkExc (excT "LookupError") #[v])
    return d
  let setV := cvarSet
  regS contextVarT "set" "value, /" fun v a => do
    let old := (← cvarGet? v).getD .unbound
    setV v a[0]!
    mkInst ctxTokenT ({ ctx := ← curCtx.get, var := v, old } : CTok)
  regS contextVarT "reset" "token, /" fun v a => do
    if !isCls (typeOf a[0]!) ctxTokenT then typeError s!"expected an instance of Token, got {← reprV a[0]!}"
    let c ← payload CTok a[0]!
    let t ← c.get
    if t.used then raise "RuntimeError" s!"{← reprV a[0]!} has already been used once"
    if !(← t.var.is v) then valueError s!"{← reprV a[0]!} was created by a different ContextVar"
    if !(← t.ctx.is (← curCtx.get)) then valueError s!"{← reprV a[0]!} was created in a different Context"
    c.modify ({ · with used := true })
    setV v t.old
    return .none
  regS contextVarT "__repr__" "" fun v _ => do
    let d ← vd v
    let df ← if d.default matches .unbound then pure "" else return mkText s!"<ContextVar name={← reprV d.name} default={← reprV d.default} at {← addrText v}>"
    return mkText s!"<ContextVar name={← reprV d.name}{df} at {← addrText v}>"
  regStatic ctxTokenT "__new__" fun _ _ => raise "RuntimeError" "Tokens can only be created by ContextVars"
  regV ctxTokenT "MISSING" ctxMissing
  regGet ctxTokenT "var" (fun v => return (← (← payload CTok v).get).var)
  regGet ctxTokenT "old_value" (fun v => return dUnb (← (← payload CTok v).get).old ctxMissing)
  regS ctxTokenT "__repr__" "" fun v _ => do
    let t ← (← payload CTok v).get
    return mkText s!"<Token{if t.used then " used" else ""} var={← reprV t.var} at {← addrText v}>"
  regV ctxTokenT "__hash__" .none
  defMod "_contextvars" do
    return [("Context", contextT), ("ContextVar", contextVarT), ("Token", ctxTokenT), ← fnS "_contextvars" "copy_context" "" fun _ => do copy (← curCtx.get)]

initialize exitFns : Cell (Array (Value × Array Value × Kw)) ← mkCell #[]
def runExitFns : M Unit := do
  repeat
    let some (f, a, kw) := (← exitFns.get).back? | break
    exitFns.modify (·.pop)
    try discard <| callKw f a kw
    catch e => (← unraisableHook.get) e "Exception ignored in atexit callback" f
    if (← exitFns.get).isEmpty then break

/-- Would the collector of CPython follow this object? Once it has run, dicts and tuples are left out when nothing in them may be followed. -/
partial def tracked (v : Value) : M Bool := do
  -- tuples in tuples without end: that something in them may be followed is the safe answer
  if ← stackLow then return true
  match v with
  | .cls r =>
    -- types that C code makes when its module is loaded are tracked, those that are static are not
    let d ← rdCls r
    return !d.builtin || !["builtins", "types", "datetime", "decimal", "weakref", "contextvars"].contains d.module && d.name != "OrderedDict"
  | .tuple xs => xs.anyM inside
  | .dict r => (← rdDict r).items.anyM fun (k, x) => inside k <||> inside x
  | .obj (.cls r) _ p =>
    if p matches .owned .. then if let some b ← (← nativeTracked.get) v then return b
    if let some b ← (← gcClass.get) r then return b
    if (← rdCls r).builtin then if let some (.int f) ← tryAttr (.cls r) "__flags__" then return f.toNat &&& 0x4000 != 0
    return !(p matches .unbound) || !(isCls (Value.cls r) objectT)
  | .int _ | .float _ | .str _ | .wide _ | .bytes _ | .none | .bool _ | .complex .. | .ellipsis | .notImpl | .bytearray _ | .range .. => return false
  | _ => return true
where
  -- a dict may change later
  inside (x : Value) : M Bool := match x with | .dict _ => pure true | x => tracked x

/-- The attributes that the `tp_traverse` of an exception visits before those of `BaseException`, for each class that adds some. -/
def excVisits : List (String × List Nm) := [("StopIteration", ["value"]), ("SystemExit", ["code"]), ("BaseExceptionGroup", ["message", "exceptions"]),
  ("ImportError", ["msg", "name", "path", "name_from"]), ("OSError", ["errno", "strerror", "filename", "filename2"]), ("NameError", ["name"]), ("AttributeError", ["obj", "name"]),
  ("SyntaxError", ["msg", "filename", "lineno", "offset", "end_lineno", "end_offset", "text", "print_file_and_line"]), ("UnicodeError", ["encoding", "object", "reason"])]

/-- For each iterator of `itertools`, the places of its state (`Itertools.lean`) that CPython visits, in its order: the others are numbers in C there. -/
def itVisits : List (String × List Nat) := [("accumulate", [2, 1, 0, 3]), ("batched", [0]), ("chain", [1, 0]), ("combinations", [0]), ("combinations_with_replacement", [0]), ("compress", [0, 1]),
  ("cycle", [0, 1]), ("dropwhile", [1, 0]), ("filterfalse", [1, 0]), ("groupby", [0, 1, 2, 3, 4]), ("_grouper", [0, 1]), ("islice", [0]), ("pairwise", [0, 1]), ("permutations", [0]), ("product", [0, 3]),
  ("repeat", [0]), ("starmap", [1, 0]), ("takewhile", [1, 0]), ("_tee", [0])]
/-- What an iterator of `itertools` of this kind visits after its type. -/
def visitsOfIt (kind : String) (s : Array Value) : Option (Array Value) :=
  if kind == "count" then
    -- two numbers in C as long as they fit
    match s with
    | #[.int n, .int 1] => some (if n.natAbs < 2 ^ 63 - 1 then #[.int 1] else #[.int n, .int 1])
    | _ => some s
  else if kind == "zip_longest" then match s with
    | #[.tuple its, fill, _] => some #[.tuple its, .tuple (.replicate its.size .none), fill]
    | _ => none
  else do
    let l ← itVisits.lookup kind
    let a := (l.filterMap fun i => s[i]?).toArray.filter (!· matches .unbound)
    -- `None` stands here for an iterator that is exhausted, or for no function
    return if ["cycle", "islice", "accumulate"].contains kind && a[0]? matches some Value.none then a.extract 1 else a

/-- What `tp_traverse` visits in CPython, in its order, for `gc.get_referents`. For the types that are not named here it is `allReferents`. Two things are not known here: whether the
`__dict__` of an instance was asked for and dropped (CPython visits the dict from then on, and its values before), and the function of a generator or a frame. -/
def visits (v : Value) : M (Array Value) := do
  match v with
  | .list _ | .tuple _ | .dict _ => inside v .none
  | .cls _ =>
    if (← flagsOf v) &&& 0x200 == 0 then return #[]
    let own := (← allReferents v).filter (· matches .dict _)
    attrs v ["__mro__", "__bases__", "__base__"] own
  | .func r =>
    let o ← attrs v ["__code__", "__globals__", "__builtins__", "__module__", "__defaults__", "__kwdefaults__"] #[]
    let o ← attrs v ["__name__"] (o.push (← getattr v "__doc__"))
    let d ← funcDict r
    let o := if (← rdDict d).live == 0 then o else o.push (.dict d)
    let o ← attrs v ["__closure__"] o
    let f ← rdFunc r
    let o ← pure (if f.ann matches .none then o else o.push f.ann)
    let o ← if f.typeParams matches .none then pure o else attrs v ["__type_params__"] o
    attrs v ["__qualname__"] o
  | .gen k r =>
    let o ← attrs v ["__name__", "__qualname__"] #[]
    let st ← (r.ref GenState).get
    if st.status matches .done then return o
    let o ← attrs v [if k == 0 then "gi_code" else if k == 1 then "cr_code" else "ag_code"] o
    if st.status matches .running then return o
    return o ++ (← st.frame.locals.get).extract 0 st.frame.code.info.slotNames.size
  | .iter _ u =>
    match ← (u.ref Iter).get with
    | .map f its => return #[.tuple its, f]
    | .filter f it => return #[it, f]
    | .zip its _ last => return #[.tuple its, .tuple (← filled (← last.get) its.size)]
    | .enum it _ last => return #[it, .tuple (← filled (← last.get) 2)]
    | .str s .. => return #[mkText s]  -- one form: a field, not a value
    | .fn _ s | .via _ s =>
      let c := typeOf v
      let .cls r := c | allReferents v
      let d ← rdCls r
      if d.module == "itertools" then if let some a := visitsOfIt d.name (← s.get) then return #[c] ++ a
      allReferents v
    | _ => allReferents v
  | .obj c _ _ =>
    if (cell? v).isSome then return ← allReferents v
    if (← flagsOf c) &&& 0x4000 == 0 then return #[]
    if let .obj _ _ (.owned g .unbound) := v then if (← g.block) != 0 then
      -- the block shows all but the dict that Lean has, which comes before the class
      let r ← (← blockRefs.get) (← g.block)
      let some d ← dictOf? v | return r
      if (← rdDict d).live == 0 || r.any (fun x => x matches .dict _) then return r
      let i := (r.findIdx? fun x => match x, c with | .cls a, .cls b => a.addr == b.addr | _, _ => false).getD r.size
      return r.extract 0 i ++ #[.dict d] ++ r.extract i
    -- the slots of each class, the last class first
    let mut out := #[]
    let mut k := c
    let mut first := true
    repeat
      let .cls r := k | break
      let d ← rdCls r
      if d.builtin || d.native then break
      first := false
      let .obj _ a _ := v | break
      out := out ++ (← rdDict a).slots.extract (d.nslots - d.members.size) d.nslots
      k ← getattr k "__base__"
    if first then
      -- `ExceptionGroup` is a class like those of a program
      let own ← if v.prim matches .exc _ then pure ((← flagsOf c) &&& 0x200 != 0) else pure false
      return (if own then #[c] else #[]) ++ (← inside v c)
    let has (k : Value) : BaseIO Bool := do match k with | .cls r => return (← rdCls r).hasDict | _ => return false
    if (← has c) then if !(← has k) then if let some d ← dictOf? v then
      let x ← rdDict d
      if x.live != 0 then out := if bare v then out ++ x.items.map (·.2) else out.push (.dict d)
    if (← flagsOf k) &&& 0x200 == 0 then out := out.push c
    return out ++ (← inside v c)
  | .bi _ k _ => attrs v (if k == 0 then ["__self__", "__module__"] else ["__objclass__"]) #[]
  | .desc .. => attrs v ["__objclass__"] #[]
  | .meth a b _ => if b matches .bi _ 2 _ then return #[b, a] else allReferents v
  | _ => allReferents v
where
  flagsOf (c : Value) : M Nat := return match ← tryAttr c "__flags__" with | some (.int f) => f.toNat | _ => 0
  /-- An instance with nothing but its attributes and slots. -/
  bare (v : Value) : Bool := v matches .obj _ _ .unbound | .obj _ _ (.owned _ .unbound)
  /-- What it was made from, as pickle says it. -/
  made (v : Value) : M (Array Value) := do match ← callMeth v "__reduce__" #[] with | .tuple #[_, .tuple a] => return a | _ => return #[]
  filled (a : Array Value) (n : Nat) : BaseIO (Array Value) := return if a.isEmpty then .replicate n .none else a
  /-- The attributes that are not `None`, after `out`. -/
  attrs (v : Value) (names : List Nm) (out : Array Value) : M (Array Value) :=
    names.foldlM (init := out) fun o n => do match ← tryAttr v n with | some .none | none => return o | some x => return o.push x
  /-- A table whose keys are all texts shows its values only. -/
  table (r : U) : BaseIO (Array Value) := do
    let its := (← rdDict r).items
    return if its.all fun (k, _) => k matches .str _ | .wide _ then its.map (·.2) else its.foldl (fun a (k, x) => (a.push x).push k) #[]
  /-- What the built-in part of an object shows; `c` is its class. -/
  inside (v c : Value) : M (Array Value) := do
    let named (m n : String) : M Bool := do if c matches .none then pure false else isSubclassRaw c (← getattr (← importModule m) n)
    match v.prim with
    | .list r => return (← rdList r).reverse
    | .tuple t => return t.reverse
    | .dict r =>
      if ← named "_collections" "defaultdict" then return (← attrs v ["default_factory"] #[c]) ++ (← table r)
      if ← named "_collections" "OrderedDict" then return (← rdDict r).items.map (·.1) ++ (← table r)
      table r
    | .exc _ =>
      let mut out := #[]
      for (n, names) in excVisits do if ← named "builtins" n then out ← attrs v names out
      if out.isEmpty then if ← named "builtins" "StopIteration" then out := #[.none]
      if let some d ← dictOf? v then if (← rdDict d).live != 0 then out := out.push (.dict d)
      attrs v ["args", "__traceback__", "__cause__", "__context__"] out
    | .staticm r | .classm r =>
      let o := #[← (r.ref Value).get]
      if let some d ← dictOf? v then if (← rdDict d).live != 0 then return o.push (.dict d)
      return o
    | .super .. => allReferents v
    | .prop _ => return (← allReferents v).extract 1
    | _ =>
      if ← named "_collections" "deque" then return #[c] ++ (← toArr (← call (← getattr (← getattr (← importModule "_collections") "deque") "__iter__") #[v]))
      if ← named "functools" "partial" then
        let o ← attrs v ["func", "args", "keywords"] #[c]
        if let some d ← dictOf? v then if (← rdDict d).live != 0 then return o.push (.dict d)
        return o
      if ← named "types" "SimpleNamespace" then return ← attrs v ["__dict__"] #[]
      if ← named "types" "GenericAlias" then return ← attrs v ["__origin__", "__args__"] #[]
      if ← named "types" "UnionType" then return ← attrs v ["__args__"] #[]
      if ← named "operator" "itemgetter" then return #[c] ++ (match ← made v with | #[x] => #[x] | a => #[.tuple a])
      if ← named "operator" "attrgetter" then return #[.tuple (← made v), c]
      if ← named "re" "Pattern" then
        -- the names of the groups, and their places the other way round, if there are any
        let .dict d := (← callMeth (← getattr v "groupindex") "copy" #[]).prim | return #[c]
        let its := (← rdDict d).items
        if its.isEmpty then return ← attrs v ["pattern"] #[c]
        let .int n ← getattr v "groups" | return #[c]
        let back := its.foldl (fun a (k, i) => match i with | .int i => a.set! i.toNat k | _ => a) (Array.replicate (n.toNat + 1) Value.none)
        return ← attrs v ["pattern"] #[c, .dict d, .tuple back]
      if ← named "re" "Match" then return ← attrs v ["string", "re"] #[c]
      if isCls c tracebackT then return ← attrs v ["tb_next", "tb_frame"] #[]
      if isCls c frameT then
        let .obj _ _ (.opq u) := v | return #[]
        let f ← (u.ref Frame).get
        let o ← attrs v ["f_back", "f_trace"] #[]
        -- one that runs, or belongs to a generator that has not ended, does not show what it holds
        if let .gen _ r ← frameGen f then if !((← (r.ref GenState).get).status matches .done) then return o
        let mut cur ← curFrame.get
        repeat
          let some x := cur | break
          if sameFrame x f then return o
          cur := x.back
        return (← attrs v ["f_code"] o) ++ (← f.locals.get).extract 0 f.code.info.slotNames.size
      if bare v then return #[]
      let r ← allReferents v
      return if (← flagsOf c) &&& 0x200 == 0 then r.extract 1 else r

/-- `gc.set_debug`, `gc.set_threshold`. -/
initialize gcDebug : Cell Int ← mkCell 0
initialize gcThreshold : Cell Value ← mkCell (.tuple #[.int 700, .int 10, .int 10])

def initSmall : BaseIO Unit := do
  defMod "atexit" do
    let f (n sig : String) (g : Array Value → M Value) := fnS "atexit" n sig g
    return [("register", ← fnV "register" fun a kw => do
        if a.isEmpty then typeError "register() takes at least 1 argument (0 given)"
        if !(← isCallable a[0]!) then typeError "the first argument must be callable"
        exitFns.modify (·.push (a[0]!, a.extract 1 a.size, kw)); return a[0]!),
      ← f "unregister" "func, /" fun a => do
        let mut out := #[]
        for x in ← exitFns.get do if !(← eqv x.1 a[0]!) then out := out.push x
        exitFns.set out; return .none,
      ← f "_clear" "" fun _ => do exitFns.set #[]; return .none, ← f "_run_exitfuncs" "" fun _ => do runExitFns; return .none,
      ← f "_ncallbacks" "" fun _ => return .int (← exitFns.get).size]
  defMod "_string" do
    return [
      ← fnS "_string" "formatter_parser" "format, /" fun a => do
        let some s := a[0]!.prim.text? | typeError s!"expected str, got {← typeName a[0]!}"
        getIter (← mkList (← fmtParse s)),
      ← fnS "_string" "formatter_field_name_split" "field_name, /" fun a => do
        let some s := a[0]!.prim.text? | typeError s!"expected str, got {← typeName a[0]!}"
        let (first, rest, bad) ← fmtSplit s
        if let some e := bad then throw e
        return .tuple #[first, ← getIter (← mkList (rest.map fun (a, v) => .tuple #[.bool a, v]))]]
  let dbg := gcDebug
  let frozen ← mkCell ({} : Std.HashSet Nat)
  let thr := gcThreshold
  defMod "gc" do
    let cbs ← mkList #[]
    let garbage ← mkCell (#[] : Array Value)
    let garbageV := Value.list garbage.ref
    gcHeard.set do match ← (toArr cbs : M _).toBaseIO with | .ok fs => return !fs.isEmpty | _ => return false
    followHook.set fun v => do match ← (tracked v).toBaseIO with | .ok b => return b | _ => return false
    let say (what : String) (v : Value) : BaseIO Unit := do
      discard <| (do (← IO.getStderr).putStr s!"gc: {what} <{← typeName v} {← addrText v}>\n" : IO Unit).toBaseIO
    legacyKeep.set fun vs => do
      let bad ← vs.filterM isLegacy
      if bad.isEmpty then return 0
      let all : Std.HashSet USize ← vs.foldlM (init := {}) fun s v => return s.insert (← Gc.homeOf v)
      let left ← (← reachable bad).filterM fun v => do
        let h ← Gc.homeOf v
        return h != 0 && all.contains h
      let flags := (← dbg.get).toNat
      if flags &&& 4 != 0 then for v in left do say "uncollectable" v
      garbage.modify (· ++ if flags &&& 32 != 0 then left else bad)
      return left.size
    gcEnd.set do
      let n := (← garbage.get).size
      let flags := (← dbg.get).toNat
      if n == 0 || flags &&& 32 != 0 then return
      let listed := flags &&& 4 != 0
      let msg := s!"gc: {n} uncollectable objects at shutdown" ++ if listed then "" else "; use gc.set_debug(gc.DEBUG_UNCOLLECTABLE) to list them"
      try
        discard <| warnExplicit (excT "ResourceWarning") (mkText msg) (.lit "gc") 0 (.lit "gc") .none .unbound .none
        if listed then
          let t ← reprV garbageV
          discard <| (do (← IO.getStderr).putStr s!"      {t}\n" : IO Unit).toBaseIO
      catch e => (← unraisableHook.get) e "" .none
    gcTell.set fun start g n left => do
      if !start then
        -- every collection is a full one, whatever was asked for
        gcSince.modify fun (b, c) => if g == 0 then (b + 1, c) else if g == 1 then (0, c + 1) else (0, 0)
        gcAsked.modify fun s => s.set! g (let (k, m, u) := s[g]!; (k + 1, m + n, u + left))
      let .ok fs ← (toArr cbs : M _).toBaseIO | return
      if fs.isEmpty then return
      let info ← mkU (Dict.ofStrs [("generation", .int g), ("collected", .int n), ("uncollectable", .int left)])
      for f in fs do
        if let .error e ← (call f #[mkText (if start then "start" else "stop"), .dict info] : M _).toBaseIO then (← unraisableHook.get) e "Exception ignored in: " f
    let f (n sig : String) (g : Array Value → M Value) := fnS "gc" n sig g
    return [("DEBUG_STATS", .int 1), ("DEBUG_COLLECTABLE", .int 2), ("DEBUG_UNCOLLECTABLE", .int 4), ("DEBUG_SAVEALL", .int 32), ("DEBUG_LEAK", .int 38),
      ("garbage", garbageV), ("callbacks", cbs),
      ← f "enable" "" fun _ => do
        if !(← gcEnabled.get) then gcHasten (← gcNear)
        gcSwitch true
        return .none, ← f "disable" "" fun _ => do gcSwitch false; return .none,
      ← f "isenabled" "" fun _ => return .bool (← gcEnabled.get),
      ← f "collect" "generation=" fun a => do
        let g ← optInt a[0]! 2
        if g < 0 || g > 2 then valueError "invalid generation"
        if ← hosted.get then raise "NotImplementedError" "gc.collect is not supported in a program written in Lean"
        runPending
        let n ← collect g.toNat
        gcSoon
        if ← Gc.lacking.get then outOfMemory
        return .int n,
      ← f "set_debug" "flags, /" fun a => do
        let n ← cInt a[0]!
        if n.toNat &&& 1 != 0 then raise "NotImplementedError" "gc.DEBUG_STATS is not supported"
        dbg.set n
        showGarbage.set <| if n.toNat &&& 34 == 0 then none else some fun vs => do
          let vs ← vs.filterM fun v => do match ← (tracked v).toBaseIO with | .ok b => return b | _ => return false
          if n.toNat &&& 2 != 0 then for v in vs do say "collectable" v
          if n.toNat &&& 32 != 0 then
            garbage.modify (· ++ vs)
            return true
          return false
        return .none,
      ← f "get_debug" "" fun _ => return .int (← dbg.get),
      ("set_threshold", ← fnV "set_threshold" fun a kw => do
        if !kw.isEmpty then typeError "set_threshold() takes no keyword arguments"
        let .tuple o ← thr.get | return .none
        thr.set (.tuple #[a[0]?.getD o[0]!, a[1]?.getD o[1]!, a[2]?.getD o[2]!])
        let n ← index (a[0]?.getD (.int 0))
        let n := if n ≤ 0 then gcNever else min n.toNat gcNever
        -- 700 stands for what happens when nothing was asked for
        gcEvery.set (if n == 700 then none else some n)
        if n < gcNever then gcHasten (if n == 700 then 200000 else n)
        return .none),
      ← f "get_threshold" "" fun _ => thr.get, ← f "get_count" "" fun _ => do
        let (b, c) ← gcSince.get
        return .tuple #[.int (← Gc.made).toNat, .int b, .int c],
      ← f "get_stats" "" fun _ => do
        -- those not asked for count as full ones
        let (k, m, u) ← gcStats.get
        let s ← gcAsked.get
        mkList (← (Array.range 3).mapM fun i => do
          let (a, b, c) := if i == 2 then (k - s[0]!.1 - s[1]!.1, m - s[0]!.2.1 - s[1]!.2.1, u - s[0]!.2.2 - s[1]!.2.2) else s[i]!
          return .dict (← mkU (Dict.ofStrs [("collections", .int a), ("collected", .int b), ("uncollectable", .int c)]))),
      -- frozen objects are examined all the same: only their number is known
      ← f "freeze" "" fun _ => do
        let ids ← (← liveObjects).mapM fun v => idOf v
        frozen.modify (·.insertMany ids)
        return .none,
      ← f "unfreeze" "" fun _ => do frozen.set {}; return .none,
      ← f "get_freeze_count" "" fun _ => do
        let s ← frozen.get
        if s.isEmpty then return .int 0
        return .int (← (← liveObjects).filterM fun v => return s.contains (← idOf v)).size,
      ← f "is_tracked" "obj, /" fun a => return .bool (← tracked a[0]!),
      ← f "is_finalized" "obj, /" fun a => do
        -- objects with a finalizer are marked until it has run
        match a[0]! with
        | .obj _ _ (.owned ..) => return .bool false
        | .obj c _ _ => return .bool (← lookupMro c "__del__").isSome
        | _ => return .bool false,
      ← f "get_objects" "generation=" fun a => do
        audit "gc.get_objects" #[if a[0]! matches .unbound | .none then .int (-1) else a[0]!]
        if a[0]! matches .unbound | .none then return ← mkList ((← liveObjects).map cellV)
        let g ← cInt a[0]!
        if g < 0 then valueError "generation parameter cannot be negative"
        if g > 2 then valueError "generation parameter must be less than the number of available generations (3)"
        let middle ← middleAged.get
        mkList ((← (← liveObjects).filterM fun v => do
          let h ← Gc.homeOf v
          if h == 0 then return g == 2
          let old ← Gc.isOld h
          return g == (if !old then 0 else if middle.contains h then 1 else 2)).map cellV),
      ("get_referrers", ← fnV "get_referrers" fun a kw => do
        if !kw.isEmpty then typeError "get_referrers() takes no keyword arguments"
        audit "gc.get_referrers" #[.tuple a]
        let mut out := #[]
        for v in ← liveObjects do
          if ← (← allReferents v).anyM (·.isIn a) then out := out.push (cellV v)
        mkList out),
      ("get_referents", ← fnV "get_referents" fun a kw => do
        if !kw.isEmpty then typeError "get_referents() takes no keyword arguments"
        audit "gc.get_referents" #[.tuple a]
        let mut out := #[]
        for v in a do
          for x in ← visits v do
            if let .dict d := x then handOut d
            if !(x matches .unbound | .dummy) then out := out.push (cellV x)
        mkList out)]
  -- `PyLong_AsUnsignedLong` does not ask for `__index__`
  let modeArg (v : Value) : M Int := do if v.prim matches .int _ | .bool _ then index v else typeError "an integer is required"
  let sf (n : String) (m v : Nat) : BaseIO (String × Value) := fnS "_stat" n "mode, /" fun a => return .bool ((← modeArg a[0]!).toNat &&& m == v)
  defMod "_stat" do
    let never (n : String) : BaseIO (String × Value) := fnS "_stat" n "mode, /" fun a => do discard <| modeArg a[0]!; return .bool false
    let mode (m : Nat) : String := Id.run do
      let k := match m &&& 0o170000 with
        | 0o100000 => "-" | 0o040000 => "d" | 0o120000 => "l" | 0o060000 => "b" | 0o020000 => "c" | 0o010000 => "p" | 0o140000 => "s" | _ => "?"
      let b (x : Nat) (c : String) := if m &&& x != 0 then c else "-"
      let e (x s : Nat) (lo up : String) := if m &&& s != 0 then (if m &&& x != 0 then lo else up) else b x "x"
      return k ++ b 0o400 "r" ++ b 0o200 "w" ++ e 0o100 0o4000 "s" "S" ++ b 0o40 "r" ++ b 0o20 "w" ++ e 0o10 0o2000 "s" "S" ++ b 4 "r" ++ b 2 "w" ++ e 1 0o1000 "t" "T"
    return (Consts.parse "_stat").map (fun (k, n) => (k, Value.int n)) ++ [
      ← sf "S_ISDIR" 0o170000 0o040000, ← sf "S_ISCHR" 0o170000 0o020000, ← sf "S_ISBLK" 0o170000 0o060000, ← sf "S_ISREG" 0o170000 0o100000,
      ← sf "S_ISFIFO" 0o170000 0o010000, ← sf "S_ISLNK" 0o170000 0o120000, ← sf "S_ISSOCK" 0o170000 0o140000,
      ← never "S_ISDOOR", ← never "S_ISPORT", ← never "S_ISWHT",
      ← fnS "_stat" "S_IMODE" "mode, /" fun a => return .int ((← modeArg a[0]!).toNat &&& 0o7777 : Nat),
      ← fnS "_stat" "S_IFMT" "mode, /" fun a => return .int ((← modeArg a[0]!).toNat &&& 0o170000 : Nat),
      ← fnS "_stat" "filemode" "mode, /" fun a => return mkText (mode (← modeArg a[0]!).toNat)]
where
  /-- `(literal, field, spec, conversion)` items of a format string. -/
  fmtParse (s : String) : M (Array Value) := do
    let cs := (String.chars! s)
    let mut out := #[]
    let mut i := 0
    while Nat.blt i cs.size do
      let (it, j) ← fmtNext cs i
      i := j
      out := out.push <| .tuple <| match it.field with
        | none => #[mkText it.lit, .none, .none, .none]
        | some (n, c, sp) => #[mkText it.lit, mkText n, mkText sp, match c with | some c => mkText c.toString | none => .none]
    return out

initialize initAbc
initialize initWarnings
initialize initWeakref
initialize initContext
initialize initSmall

end LeanPython.VM
