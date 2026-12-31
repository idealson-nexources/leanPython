/- Constructors, attributes and texts of the built-in exceptions. -/
import LeanPython.VM.Objects
set_option autoImplicit false

namespace LeanPython.VM

/-- Closest built-in ancestor with native attributes. -/
initialize fieldKinds : Std.HashSet String ← pure (Std.HashSet.ofList (excFields.map (·.1)))
def excKind (c : Value) : BaseIO String := do
  let .cls r := c | return ""
  for k in (← rdCls r).mro do
    if let .cls kr := k then
      let cd ← rdCls kr
      if cd.builtin && fieldKinds.contains cd.name then return cd.name
  return ""

def excRef (v : Value) : M U := do
  match v.prim with | .exc r => return r | _ => typeError s!"expected an exception, got {← typeName v}"

def badKw {α : Type} (k n : String) : M α := typeError s!"'{k}' is an invalid keyword argument for {n}()"

def initExcs : BaseIO Unit := do
  let ex (n : String) := excT n
  regStatic baseExcT "__new__" fun a _ => do
    let args := a.extract 1 a.size
    let k ← excKind a[0]!
    let fields := match k with
      | "StopIteration" | "SystemExit" => excInitFields k args
      | _ => .empty
    newObj a[0]! (.exc (← mkU ({ args, fields } : ExcData)))
  let noKw (a : Array Value) (kw : Kw) : M Unit := do if !kw.isEmpty then typeError s!"{← typeName a[0]!}() takes no keyword arguments"
  let setArgs (a : Array Value) : M U := do
    let r ← excRef a[0]!
    modExc r ({ · with args := a.extract 1 a.size })
    return r
  let setF (r : U) (n : String) (v : Value) : M Unit := modExc r fun d => { d with fields := d.fields.setStr n v }
  reg baseExcT "__init__" fun a kw => do noKw a kw; discard <| setArgs a; return .none
  for (n, f) in [("StopIteration", "value"), ("SystemExit", "code")] do
    reg (ex n) "__init__" fun a kw => do
      noKw a kw
      let r ← setArgs a
      setF r f (match a.size with | 1 => .none | 2 => a[1]! | _ => if n == "SystemExit" then .tuple (a.extract 1 a.size) else a[1]!)
      return .none
  for (n, ks) in [("ImportError", ["name", "path", "name_from"]), ("NameError", ["name"]), ("AttributeError", ["name", "obj"])] do
    reg (ex n) "__init__" fun a kw => do
      if kw.size > ks.length then typeError s!"{n}() takes at most {ks.length} keyword argument{if ks.length == 1 then "" else "s"} ({kw.size} given)"
      for (k, _) in kw do if !ks.contains k then badKw k n
      namedOnce kw s!"{n}()"
      let r ← setArgs a
      for k in ks do setF r k ((kw.find k).getD .none)
      if n == "ImportError" then setF r "msg" (if a.size == 2 then a[1]! else .none)
      return .none
  -- attributes
  for (c, fs) in excFields do
    for f in fs do
      regGet (ex c) f (fun v => excField v f) (some fun v x => do setF (← excRef v) f (if x matches .unbound then .none else x)) true
  let isExcV (v : Value) : BaseIO Bool := isSubclassRaw (typeOf v) baseExcT
  regGet baseExcT "args" (fun v => return .tuple (← excArgs v)) (some fun v x => do
    if x matches .unbound then typeError "args may not be deleted"
    let xs ← toArr x
    modExc (← excRef v) ({ · with args := xs }))
  let ed (v : Value) : M ExcData := do rdExc (← excRef v)
  regGet baseExcT "__traceback__" (fun v => return (← ed v).tb) (some fun v x => do
    if x matches .unbound then typeError "__traceback__ may not be deleted"
    if !(x matches .none) && !isCls (typeOf x) tracebackT then typeError "__traceback__ must be a traceback or None"
    modExc (← excRef v) ({ · with tb := x }))
  regGet baseExcT "__cause__" (fun v => return (← ed v).cause) (some fun v x => do
    if x matches .unbound then typeError "__cause__ may not be deleted"
    if !(x matches .none) && !(← isExcV x) then typeError "exception cause must be None or derive from BaseException"
    modExc (← excRef v) ({ · with cause := x, suppress := true }))
  regGet baseExcT "__context__" (fun v => return contextOf (← ed v)) (some fun v x => do
    if x matches .unbound then typeError "__context__ may not be deleted"
    if !(x matches .none) && !(← isExcV x) then typeError "exception context must be None or derive from BaseException"
    modExc (← excRef v) ({ · with context := x }))
  regGet baseExcT "__suppress_context__" (fun v => return .bool (← ed v).suppress) (some fun v x => do
    if x matches .unbound then typeError "can't delete numeric/char attribute"
    let .bool b := x | typeError "attribute value type must be bool"
    modExc (← excRef v) ({ · with suppress := b })) true
  let hasState (v : Value) : M (Option Value) := do
    let some d ← dictOf? v | return none
    let x ← rdDict d
    if x.live > 0 || x.entries.size > 0 || (← ed v).fields.getStr? "$dict" matches some _ then return some (← instDict v) else return none
  reg baseExcT "__reduce__" fun a _ => do
    let args := Value.tuple (← excArgs a[0]!)
    return .tuple (#[typeOf a[0]!, args] ++ (← hasState a[0]!).toArray)
  reg baseExcT "__setstate__" fun a _ => do
    match a[1]!.prim with
    | .none => pure ()
    | .dict r => for (k, v) in (← rdDict r).items do setattr a[0]! (← strArg k "attribute name") v
    | _ => typeError "state is not a dictionary"
    return .none
  regO baseExcT "with_traceback" 1 fun a => do setattr a[0]! "__traceback__" a[1]!; return a[0]!
  regO baseExcT "add_note" 1 fun a => do
    if !(a[1]!.prim matches .str _ | .wide _) then typeError s!"note must be a str, not '{← typeName a[1]!}'"
    match ← tryAttr a[0]! "__notes__" with
    | some (.list r) => (r.ref (Array Value)).modify (·.push a[1]!)
    | some _ => typeError "Cannot add note: __notes__ is not a list"
    | none => setattr a[0]! "__notes__" (← mkList #[a[1]!])
    return .none
  reg baseExcT "__repr__" fun a _ => do
    let args ← excArgs a[0]!
    let n ← shortName a[0]!
    if args.size == 1 then return mkText s!"{n}({← reprV args[0]!})"
    return mkText (n ++ (← reprV (.tuple args)))
  let str (v : Value) : M Value := do
    match ← excArgs v with
    | #[] => return .lit ""
    | #[x] => return mkText (← strV x)
    | xs => return mkText (← reprV (.tuple xs))
  reg baseExcT "__str__" fun a _ => str a[0]!
  reg (ex "KeyError") "__str__" fun a _ => do
    match ← excArgs a[0]! with
    | #[x] => return mkText (← reprV x)
    | _ => str a[0]!
  -- ImportError
  reg (ex "ImportError") "__str__" fun a _ => do
    match ← excField a[0]! "msg" with
    | m@(.str _) | m@(.wide _) => return m
    | _ => str a[0]!
  let withFields (n : String) (ks : List String) := reg (ex n) "__reduce__" fun a _ => do
    let e := a[0]!
    let mut d ← match ← hasState e with | some (.dict d) => pure (← rdDict d).copy | _ => pure Dict.empty
    for k in ks do
      let v ← excField e k
      if !(v matches .none) then d := d.setStr k v
    let base := #[typeOf e, .tuple (← excArgs e)]
    if d.live == 0 then return .tuple base
    return .tuple (base.push (.dict (← mkU { d with guard := none, slots := #[], fwd := none })))
  withFields "ImportError" ["name", "path", "name_from"]
  reg (ex "AttributeError") "__getstate__" fun a _ => do
    let e := a[0]!
    let mut d ← match ← hasState e with | some (.dict d) => pure (← rdDict d).copy | _ => pure Dict.empty
    let n ← excField e "name"
    if !(n matches .none) then d := d.setStr "name" n
    d := d.setStr "args" (.tuple (← excArgs e))
    return .dict (← mkU { d with guard := none, slots := #[], fwd := none })
  reg (ex "AttributeError") "__reduce__" fun a _ => do
    return .tuple #[typeOf a[0]!, .tuple (← excArgs a[0]!), ← callMeth a[0]! "__getstate__" #[]]
  -- OSError
  let osInit (args : Array Value) : Array Value × Dict :=
    let f := excInitFields "OSError" args
    (if 2 < args.size && args.size ≤ 5 then args.extract 0 2 else args, f)
  -- a number in third place is not a file name for `BlockingIOError`
  let blockingArgs (c : Value) (all : Array Value) (r : Array Value × Dict) : M (Array Value × Dict) := do
    if ← isSubclassRaw c (ex "BlockingIOError") then
      if let some x := all[2]? then
        if let some n ← index? x then return (all, (r.2.eraseStr "filename").setStr "characters_written" (.int n))
    return r
  -- the arguments are looked at by `__init__` when a class defines it and not `__new__`, otherwise by `__new__`
  let osOwnInit (c : Value) : M Bool := do
    let isBi (f : Option Value) : Bool := match f with | some (.bi ..) | some (.staticm _) => true | some (.obj _ _ (.staticm _)) => true | _ => false
    let nw ← lookupMro c "__new__"
    let own ← match nw with | some v => (match v.prim with | .staticm r => do return !((← (r.ref Value).get) matches .bi ..) | v => pure !(v matches .bi ..) : M Bool) | none => pure false
    return !isBi (← lookupMro c "__init__") && !own
  let osNew (c : Value) : M Bool := do
    match ← lookupMro c "__new__" with
    | some v => match v.prim with | .staticm r => return !((← (r.ref Value).get) matches .bi ..) | v => return !(v matches .bi ..)
    | none => return false
  regStatic (ex "OSError") "__new__" fun a kw => do
    if !(← osOwnInit a[0]!) then noKw a kw
    let args := a.extract 1 a.size
    let c := match args[0]?, isCls a[0]! (ex "OSError") && 2 ≤ args.size && args.size ≤ 5 with
      | some (.int n), true => ex (errnoClass n)
      | _, _ => a[0]!
    if (← osOwnInit c) then return ← newObj c (.exc (← mkU ({ args := #[], fields := excInitFields "OSError" #[] } : ExcData)))
    let (args, fields) ← blockingArgs c args (osInit args)
    newObj c (.exc (← mkU ({ args, fields } : ExcData)))
  reg (ex "OSError") "__init__" fun a kw => do
    if ← osNew (typeOf a[0]!) then return .none
    noKw a kw
    let args := a.extract 1 a.size
    let (args, fields) ← blockingArgs (typeOf a[0]!) args (osInit args)
    modExc (← excRef a[0]!) ({ · with args, fields })
    return .none
  regGet (ex "OSError") "characters_written" (fun v => do
    match ← excField v "characters_written" with
    | .none => attrError "characters_written"
    | n => return n) (some fun v x => do
    if x matches .unbound then
      if (← excField v "characters_written") matches .none then attrError "characters_written"
      setF (← excRef v) "characters_written" .none
    else setF (← excRef v) "characters_written" (.int (← index x)))
  reg (ex "OSError") "__str__" fun a _ => do
    let g (n : String) := excField a[0]! n
    let e ← g "errno"
    let s ← g "strerror"
    match ← g "filename", ← g "filename2" with
    | .none, _ => if e matches .none || s matches .none then str a[0]! else return mkText s!"[Errno {← strV e}] {← strV s}"
    | f, .none => return mkText s!"[Errno {← strV e}] {← strV s}: {← reprV f}"
    | f, h => return mkText s!"[Errno {← strV e}] {← strV s}: {← reprV f} -> {← reprV h}"
  reg (ex "OSError") "__reduce__" fun a _ => do
    let e := a[0]!
    let mut args ← excArgs e
    let f ← excField e "filename"
    if args.size == 2 && !(f matches .none) then
      let h ← excField e "filename2"
      args := args.push f
      if !(h matches .none) then args := args ++ #[.none, h]
    return .tuple (#[typeOf e, .tuple args] ++ (← hasState e).toArray)
  -- SyntaxError
  reg (ex "SyntaxError") "__init__" fun a kw => do
    noKw a kw
    let r ← setArgs a
    for f in (excFields.lookup "SyntaxError").getD [] do setF r f .none
    if a.size ≥ 2 then setF r "msg" a[1]!
    if a.size == 3 then
      let info ← toArr a[2]!
      if info.size < 4 then typeError s!"function takes at least 4 arguments ({info.size} given)"
      if info.size > 6 then typeError s!"function takes at most 6 arguments ({info.size} given)"
      for (f, i) in [("filename", 0), ("lineno", 1), ("offset", 2), ("text", 3), ("end_lineno", 4), ("end_offset", 5)] do setF r f (info[i]?.getD .none)
      if info.size == 5 then typeError "end_offset must be provided when end_lineno is provided"
    return .none
  reg (ex "SyntaxError") "__str__" fun a _ => do
    let m ← strV (← excField a[0]! "msg")
    let file := match ← excField a[0]! "filename" with | .str f | .wide f => some (f.splitOn "/").getLast! | _ => none
    let line := match ← excField a[0]! "lineno" with | .int n => some n | _ => none
    return mkText (match file, line with
      | some f, some l => s!"{m} ({f}, line {l})"
      | some f, none => s!"{m} ({f})"
      | none, some l => s!"{m} (line {l})"
      | none, none => m)
  -- Unicode errors
  for (n, names) in [("UnicodeDecodeError", ["encoding", "object", "start", "end", "reason"]), ("UnicodeEncodeError", ["encoding", "object", "start", "end", "reason"]),
      ("UnicodeTranslateError", ["object", "start", "end", "reason"])] do
    reg (ex n) "__init__" fun a kw => do
      noKw a kw
      let k := names.length
      if a.size != k + 1 then typeError s!"function takes exactly {k} arguments ({a.size - 1} given)"
      let mut vals := #[]
      for f in names, i in [1:k + 1] do
        let v := a[i]!
        let bad {α : Type} (t : String) : M α := do typeError s!"argument {i} must be {t}, not {← typeName v}"
        let conv : M Value := do
          if f == "start" || f == "end" then
            match ← index? v with
            | some n => return .int n
            | none => typeError s!"'{← typeName v}' object cannot be interpreted as an integer"
          if f == "object" && n == "UnicodeDecodeError" then
            match ← bytesOf? v with
            | some b => return .bytes b
            | none => typeError s!"a bytes-like object is required, not '{← typeName v}'"
          match v.prim with | .str _ | .wide _ => return v | _ => bad "str"
        let v ← conv
        vals := vals.push v
      let r ← setArgs a
      for f in names, v in vals do setF r f v
      return .none
    reg (ex n) "__str__" fun a _ => do
      let g (n : String) := excField a[0]! n
      let o ← g "object"
      if o matches .none then return .lit ""
      let enc ← strV (← g "encoding")
      let why ← strV (← g "reason")
      let s ← index (← g "start")
      let e ← index (← g "end")
      let verb := if n == "UnicodeDecodeError" then "decode" else if n == "UnicodeEncodeError" then "encode" else "translate"
      let head := if n == "UnicodeTranslateError" then "can't translate" else s!"'{enc}' codec can't {verb}"
      if e == s + 1 && s ≥ 0 then
        match o.prim with
        | .bytes b => if s < b.size then return mkText s!"{head} byte 0x{hexPad (b.get! s.toNat).toNat 2} in position {s}: {why}"
        | .str t | .wide t => if s < lenP t then
            let c := (points t)[s.toNat]!
            let x := if c < 256 then "\\x" ++ hexPad c 2 else if c < 65536 then "\\u" ++ hexPad c 4 else "\\U" ++ hexPad c 8
            return mkText s!"{head} character '{x}' in position {s}: {why}"
        | _ => pure ()
      return mkText s!"{head} {if n == "UnicodeDecodeError" then "bytes" else "characters"} in position {s}-{e - 1}: {why}"
  -- exception groups
  let grp := ex "BaseExceptionGroup"
  regStatic grp "__new__" fun a _ => do
    if a.size != 3 then typeError s!"BaseExceptionGroup.__new__() takes exactly 2 arguments ({a.size - 1} given)"
    if !(a[1]!.prim matches .str _ | .wide _) then typeError s!"argument 1 must be str, not {← typeName a[1]!}"
    let isSeq ← match a[2]!.prim with
      | .list _ | .tuple _ | .str _ | .wide _ | .bytes _ | .range .. | .bytearray _ => pure true
      | .set _ | .dict _ | .fset _ => pure false
      | _ => pure (← special a[2]! "__getitem__").isSome
    if !isSeq then typeError "second argument (exceptions) must be a sequence"
    let xs ← toArr a[2]!
    if xs.isEmpty then valueError "second argument (exceptions) must be a non-empty sequence"
    let mut allExc := true
    for h : i in [0:xs.size] do
      if !(← isExcV xs[i]) then valueError s!"Item {i} of second argument (exceptions) is not an exception"
      if !(← isExc xs[i] "Exception") then allExc := false
    let mut c := a[0]!
    if isCls c (ex "ExceptionGroup") then
      if !allExc then typeError "Cannot nest BaseExceptions in an ExceptionGroup"
    else if isCls c grp then
      if allExc then c := ex "ExceptionGroup"
    else if !allExc && (← isSubclassRaw c (ex "Exception")) then typeError s!"Cannot nest BaseExceptions in '{← clsName c}'"
    newObj c (.exc (← mkU ({ args := #[a[1]!, a[2]!], fields := Dict.ofStrs [("message", a[1]!), ("exceptions", .tuple xs)] } : ExcData)))
  for f in ["message", "exceptions"] do regGet grp f (fun v => excField v f) none true
  reg grp "__init__" fun a kw => do noKw a kw; discard <| setArgs a; return .none
  reg grp "__str__" fun a _ => do
    let n ← match ← excField a[0]! "exceptions" with | .tuple xs => pure xs.size | _ => pure 0
    return mkText s!"{← strV (← excField a[0]! "message")} ({n} sub-exception{if n == 1 then "" else "s"})"
  reg grp "derive" fun a kw => do
    if !kw.isEmpty then typeError "BaseExceptionGroup.derive() takes no keyword arguments"
    if a.size != 2 then typeError s!"function takes exactly 1 argument ({a.size - 1} given)"
    call grp #[← excField a[0]! "message", a[1]!]
  let matcher (v : Value) : M (Value → M Bool) := do
    let isT (t : Value) : BaseIO Bool := do match t with | .cls _ => isSubclassRaw t baseExcT | _ => return false
    if ← isT v then return fun e => isSubclassRaw (typeOf e) v
    if let .tuple ts := v.prim then
      if ← ts.allM (fun t => do isT t) then return fun e => ts.anyM fun t => isSubclassRaw (typeOf e) t
    else if !(v matches .cls _) && (← lookupMro (← typeOfM v) "__call__").isSome then return fun e => do truthy (← call v #[e])
    typeError "expected a function, exception type or tuple of exception types"
  let two (n : String) (f : Value → Value → M Value) := reg grp n fun a kw => do
    if !kw.isEmpty then typeError s!"BaseExceptionGroup.{n}() takes no keyword arguments"
    arity n (a.extract 1 a.size) 1 1
    let (x, y) ← splitExc a[0]! (← matcher a[1]!)
    f x y
  two "split" fun v w => return .tuple #[v, w]
  two "subgroup" fun v _ => return v
  regClass grp "__class_getitem__" fun a _ => do (← aliasHook.get) a[0]! a[1]!
  -- those that CPython defines by `SimpleExtendsException` have a `__new__` of their own, which does the same
  for n in ["ArithmeticError", "AssertionError", "BufferError", "BytesWarning", "DeprecationWarning", "EOFError", "EncodingWarning", "Exception", "FloatingPointError",
      "FutureWarning", "GeneratorExit", "ImportWarning", "IndexError", "KeyboardInterrupt", "LookupError", "MemoryError", "NotImplementedError", "OverflowError",
      "PendingDeprecationWarning", "RecursionError", "ReferenceError", "ResourceWarning", "RuntimeError", "RuntimeWarning", "StopAsyncIteration", "SyntaxWarning",
      "SystemError", "TypeError", "UnicodeDecodeError", "UnicodeEncodeError", "UnicodeError", "UnicodeTranslateError", "UnicodeWarning", "UserWarning", "ValueError",
      "Warning", "ZeroDivisionError"] do
    if let some (.bi _ _ f) ← lookupMro baseExcT "__new__" then
      let same := (← rdFn f).fn
      regStatic (ex n) "__new__" same
  if let .cls r := ex "ExceptionGroup" then modDict (← rdCls r).ns (·.eraseStr "__init__")
  for c in excTypes.toList do
    if let .cls r := c.2.1 then
      if let some (.bi _ _ f) := (← rdDict (← rdCls r).ns).getStr? "__new__" then
        if !["OSError", "BaseExceptionGroup"].contains c.1 then (f.ref NFn).modify ({ · with keeps := true })
  if let some (.bi _ _ g) ← lookupMro baseExcT "__init__" then excInit.set (← rdFn g).fn

end LeanPython.VM
