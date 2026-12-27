/- `_elementtree`: the elements, tree builder and parser of `xml.etree.ElementTree`, after `_elementtree.c`. -/
import LeanPython.VM.Lib.Expat
import LeanPython.VM.Builtins
set_option autoImplicit false

namespace LeanPython.VM.Etree

-- ============================================================
-- Element
-- ============================================================

structure El where
  tag : Value := .none
  text : Value := .none
  tail : Value := .none
  /-- Dict of the attributes, unbound before the first one. -/
  attrib : Value := .unbound
  kids : Array Value := #[]
  /-- Room for children in CPython, for `__sizeof__`: 0 without any `extra` part. -/
  room : Nat := 0
instance : Nonempty El := ⟨{}⟩

initialize elemT : Value ← mkCls "xml.etree.ElementTree" "Element" (weak := true)
initialize treeT : Value ← mkCls "xml.etree.ElementTree" "TreeBuilder"
initialize parserT : Value ← mkCls "xml.etree.ElementTree" "XMLParser"
initialize parseErrorT : Value ← mkExcClass "ParseError" "xml.etree.ElementTree" (excT "SyntaxError")

def isEl (v : Value) : BaseIO Bool := isSubclassRaw (typeOf v) elemT
def el (v : Value) : M (Cell El) := payload El v
def notEl {α : Type} (v : Value) : M α := do typeError s!"expected an Element, not \"{← typeName v}\""
/-- The dict given as argument `i` of `fn`. -/
def dictArg (fn : String) (i : String) (v : Value) : M U := do
  match v.prim with
  | .dict r => return r
  | _ => typeError s!"{fn}() argument{i} must be dict, not {← typeName v}"

/-- State with room for `n` more children. -/
def El.grown (e : El) (n : Nat) : Nat :=
  let r := max e.room 4
  let size := e.kids.size + n
  if size > r then size / 8 + (if size < 9 then 3 else 6) + size else r

def addKid (r : Cell El) (kid : Value) : M Unit := do
  if !(← isEl kid) then notEl kid
  r.modify fun e =>
    let room := e.grown 1
    { e with room, kids := e.kids.push kid }

/-- New element; an empty dict of attributes is not kept. -/
def mkEl (tag attrib : Value) (cls : Value := elemT) : M Value := do
  let some_ : Bool ← match attrib.prim with | .dict r => pure ((← rdDict r).live > 0) | _ => pure false
  mkInst cls ({ tag, attrib := if some_ then attrib else .unbound, room := if some_ then 4 else 0 } : El)

/-- Copy an element and what it holds; `m` is the dict of `memo`. Elements in it are copied without a call to `copy.deepcopy`, as in C: the depth of the
tree has nothing to do with the limit of Python functions. -/
partial def deepEl (v memo : Value) (m : U) : M Value := do
  askRoom
  let deep (x : Value) : M Value := do
    if x matches .none | .str _ | .wide _ then return x
    if isCls (typeOf x) elemT then return ← match ← dictGet? (← rdDict m) (.int (← idOf x)) with | some y => pure y | none => deepEl x memo m
    callMeth (← (← importHook.get) "copy") "deepcopy" #[x, memo]
  let e ← (← el v).get
  let tag ← deep e.tag
  let n ← mkEl tag (← if e.attrib matches .unbound then pure .unbound else deep e.attrib)
  let r ← el n
  let text ← deep e.text
  let tail ← deep e.tail
  r.modify ({ · with text, tail })
  let mut i := 0
  repeat
    let some k := (← (← el v).get).kids[i]? | break
    addKid r (← deep k)
    i := i + 1
  dictSetR m (.int (← idOf v)) n
  return n

/-- `PyDict_Copy`: a subclass of `dict` that is not empty in memory is asked for its keys. -/
def copyOf (v : Value) (r : U) : M Value := do
  if v matches .dict _ then return ← mkDict (← rdDict r)
  let d ← mkDict Dict.empty
  if (← rdDict r).live > 0 then if let .dict q := d then dictUpdate q v
  return d
/-- Attributes from the arguments after the tag: a dict, then keywords. -/
def attribArgs (fn : String) (i : Nat) (a : Array Value) (kw : Kw) : M Value := do
  if h : i < a.size then
    let d ← copyOf a[i] (← dictArg fn s!" {i + 1}" a[i])
    if let .dict r := d then for (k, v) in kw do dictSetR r (← argKey k) v
    return d
  if kw.isEmpty then return .unbound
  let d ← match kw.find? (·.1 == "attrib") with
    | some (_, v) => match v.prim with
      | .dict r => copyOf v r
      | _ => typeError s!"attrib must be dict, not {← typeName v}"
    | none => mkDict Dict.empty
  if let .dict r := d then for (k, v) in kw do if k != "attrib" then dictSetR r (← argKey k) v
  return d

/-- The attributes, created when there are none. -/
def attribOf (r : Cell El) : M Value := do
  let e ← r.get
  if !(e.attrib matches .unbound) then return e.attrib
  let d ← mkDict Dict.empty
  r.modify fun e => { e with attrib := d, room := max e.room 4 }
  return d

/-- May this be an expression for `ElementPath`, not a mere tag? -/
def isPath (v : Value) : Bool :=
  let go (s : List Char) : Bool := Id.run do
    match s with
    | '{' :: '}' :: _ :: _ | '{' :: '*' :: '}' :: _ => return true
    | _ => pure ()
    let mut check := true
    for c in s do
      if c == '{' then check := false
      else if c == '}' then check := true
      else if check && (c == '/' || c == '*' || c == '[' || c == '@' || c == '.') then return true
    return false
  match v.prim with
  | .str s | .wide s => go s.toList
  | .bytes b => go (b.toList.map fun x => Char.ofNat x.toNat)
  | _ => true

def elementPath (name : String) (args : Array Value) : M Value := do
  callMeth (← (← importHook.get) "xml.etree.ElementPath") name args

/-- First child from `i` on whose tag equals `tag`. The children may change meanwhile. -/
partial def nextKid (r : Cell El) (tag : Value) (i : Nat) : M (Option (Nat × Value)) := do
  let some k := (← r.get).kids[i]? | return none
  if ← sameOrEq (← (← el k).get).tag tag then return some (i, k)
  nextKid r tag (i + 1)
where sameOrEq (a b : Value) : M Bool := do if (← a.is b) then return true else eqv a b

partial def allKids (r : Cell El) (tag : Value) (i : Nat) (out : Array Value) : M (Array Value) := do
  match ← nextKid r tag i with
  | some (j, k) => allKids r tag (j + 1) (out.push k)
  | none => return out

/-- Next item of `iter` and `itertext`. The state is the wanted tag, whether text is wanted, the root before the start,
then the stack of elements with the index of their next child. -/
partial def walk (st : Cell (Array Value)) : M (Option Value) := do
  let s ← st.get
  let wanted := s[0]!
  let texts := s[1]! matches .bool true
  let text (v : Value) : M (Option Value) := do
    if !(v matches .none) then if ← truthy v then return some v
    walk st
  let enter (e : Value) : M (Option Value) := do
    let x ← (← el e).get
    if texts then return ← text x.text
    if wanted matches .none then return some e
    if ← (if (← x.tag.is wanted) then pure true else eqv x.tag wanted) then return some e
    walk st
  if s.size == 3 then
    if s[2]! matches .unbound then return none
    st.set #[wanted, s[1]!, .unbound, s[2]!, .int 0]
    enter s[2]!
  else
    let p := s[s.size - 2]!
    let .int i := s[s.size - 1]! | return none
    let x ← (← el p).get
    match x.kids[i.toNat]? with
    | none =>
      st.set (s.extract 0 (s.size - 2))
      -- the text after the root does not belong to it
      if texts && s.size > 5 then text x.tail else walk st
    | some k =>
      st.modify fun s => ((s.set! (s.size - 1) (.int (i + 1))).push k).push (.int 0)
      enter k

-- ============================================================
-- TreeBuilder
-- ============================================================

structure Tb where
  root : Value := .none
  this : Value := .none
  last : Value := .none
  /-- Last node created that takes the text after it. -/
  forTail : Option Value := none
  data : Array Value := #[]
  stack : Array Value := #[]
  elemF : Value := .none
  commF : Value := .none
  piF : Value := .none
  /-- `append` of the list of events, and the events wanted. -/
  events : Option Value := none
  evStart : Option Value := none
  evEnd : Option Value := none
  evStartNs : Option Value := none
  evEndNs : Option Value := none
  evComm : Option Value := none
  evPi : Option Value := none
  insComm : Bool := false
  insPi : Bool := false
instance : Nonempty Tb := ⟨{}⟩

initialize factories : Cell (Value × Value) ← mkCell (.none, .none)

def flushData (t : Cell Tb) : M Unit := do
  let b ← t.get
  if b.data.isEmpty then return
  let text ← if b.data.size == 1 then pure b.data[0]! else
    if b.data.all (· matches .str _ | .wide _) then
      pure (mkText (b.data.foldl (fun s v => match v with | .str x | .wide x => s ++ x | _ => s) ""))
    else callMeth (.lit "") "join" #[← mkList b.data]
  let (e, after) := match b.forTail with | some e => (e, true) | none => (b.last, false)
  if isCls (typeOf e) elemT then
    let r ← el e
    let x ← r.get
    if (if after then x.tail else x.text) matches .none then
      r.modify fun x => if after then { x with tail := text } else { x with text }
      t.modify ({ · with data := #[] })
      return
  let name := if after then "tail" else "text"
  let old ← getattr e name
  setattr e name (← if old matches .none then pure text else binop .add old text)
  t.modify ({ · with data := #[] })

def addSub (e kid : Value) : M Unit := do
  if isCls (typeOf e) elemT then addKid (← el e) kid else discard <| callMeth e "append" #[kid]
def event (b : Tb) (kind : Option Value) (node : Value) : M Unit := do
  if let (some f, some k) := (b.events, kind) then discard <| call f #[.tuple #[k, node]]

def tbStart (t : Cell Tb) (tag attrib : Value) : M Value := do
  flushData t
  let b ← t.get
  let node ← if b.elemF matches .none then mkEl tag attrib else
    call b.elemF #[tag, ← if attrib matches .unbound then mkDict Dict.empty else pure attrib]
  t.modify ({ · with forTail := none })
  if !(b.this matches .none) then addSub b.this node
  else
    if !(b.root matches .none) then throw (← call parseErrorT #[.lit "multiple elements on top level"])
    t.modify ({ · with root := node })
  t.modify fun b => { b with stack := b.stack.push b.this, this := node, last := node }
  event b b.evStart node
  return node

def tbData (t : Cell Tb) (data : Value) : M Unit :=
  t.modify fun b => if b.data.isEmpty && b.last matches .none then b else { b with data := b.data.push data }

def tbEnd (t : Cell Tb) : M Value := do
  flushData t
  let b ← t.get
  if b.stack.isEmpty then indexError "pop from empty stack"
  t.set { b with last := b.this, forTail := some b.this, this := b.stack.back!, stack := b.stack.pop }
  event b b.evEnd b.this
  return b.this

/-- A comment or processing instruction. -/
def tbOther (t : Cell Tb) (pi : Bool) (args : Array Value) : M Value := do
  flushData t
  let b ← t.get
  let f := if pi then b.piF else b.commF
  let node ← if f matches .none then pure (if pi then .tuple args else args[0]!) else
    let node ← call f args
    if (if pi then b.insPi else b.insComm) && !(b.this matches .none) then
      addSub b.this node
      t.modify ({ · with forTail := some node })
    pure node
  event b (if pi then b.evPi else b.evComm) node
  return node

-- ============================================================
-- XMLParser
-- ============================================================

structure Pars where
  c : Expat.C
  target : Value
  entity : Value
  close : Option Value
  /-- The parser while it receives data. -/
  self : Cell Value
instance : Nonempty Pars := ⟨⟨Classical.choice inferInstance, .none, .none, none, Classical.choice inferInstance⟩⟩

def pars (v : Value) : M Pars := do
  let some p ← (← payload (Option Pars) v).get | valueError "XMLParser.__init__() wasn't called"
  return p

def handler (name : String) (f : Array Value → M Unit) : BaseIO Value := do
  return .bi name 0 (← mkU ({ fn := fun a _ => do f a; return .none, owner := .lit "_elementtree" } : NFn))

/-- The exact builder that receives the document. -/
def builderOf (target : Value) : M (Option (Cell Tb)) := do
  if isCls (typeOf target) treeT then return some (← payload Tb target) else return none

def setH (c : Expat.C) (i : Nat) (h : Value) : BaseIO Unit := c.modify fun p => { p with hs := p.hs.set! i h }

/-- `none` as the empty string. -/
def orEmpty (v : Value) : Value := if v matches .none then .lit "" else v

def setNs (c : Expat.C) (target : Value) : M Unit := do
  let tb ← builderOf target
  let hs ← if tb.isSome then pure none else tryAttr target "start_ns"
  let he ← if tb.isSome then pure none else tryAttr target "end_ns"
  setH c Expat.hStartNs (← handler "start_ns" fun a => do
    let args := a.map orEmpty
    match tb with
    | some t => let b ← t.get; event b b.evStartNs (.tuple args)
    | none => if let some h := hs then discard <| call h args)
  setH c Expat.hEndNs (← handler "end_ns" fun a => do
    match tb with
    | some t => let b ← t.get; event b b.evEndNs .none
    | none => if let some h := he then discard <| call h (a.map orEmpty))

def setComm (c : Expat.C) (target : Value) (h : Option Value) : M Unit := do
  let tb ← builderOf target
  setH c Expat.hComment (← handler "comment" fun a => do
    match tb with
    | some t => discard <| tbOther t false a
    | none => if let some h := h then discard <| call h a)
def setPi (c : Expat.C) (target : Value) (h : Option Value) : M Unit := do
  let tb ← builderOf target
  setH c Expat.hPi (← handler "pi" fun a => do
    match tb with
    | some t => let b ← t.get; if (b.events.isSome && b.evPi.isSome) || b.insPi then discard <| tbOther t true a
    | none => if let some h := h then discard <| call h a)

def raiseParse {α : Type} (code line col : Int) (msg : String) : M α := do
  let e ← call parseErrorT #[mkText s!"{msg}: line {line}, column {col}"]
  setattr e "code" (.int code)
  setattr e "position" (.tuple #[.int line, .int col])
  throw e

def newParser (target : Value) (encoding : Option String) : M Pars := do
  let p : Expat.P := { encName := encoding, ns := true, sep := some '}', ordered := true, acct := ← mkCell {}, dtd := ← mkCell {}, groups := ← mkCell #[] }
  let c ← mkCell p
  let entity ← mkDict Dict.empty
  let target ← if target matches .none then mkInst treeT ({} : Tb) else pure target
  let tb ← builderOf target
  let self ← mkCell Value.none
  let names : Cell (Std.HashMap String Value) ← mkCell {}
  let universal (v : Value) : M Value := do
    let some s := v.text? | return v
    if let some x := (← names.get)[s]? then return x
    let x := if s.contains '}' then mkText ("{" ++ s) else v
    names.modify (·.insert s x)
    return x
  let hStart ← tryAttr target "start"
  let hData ← tryAttr target "data"
  let hEnd ← tryAttr target "end"
  let hComm ← tryAttr target "comment"
  let hPi ← tryAttr target "pi"
  let close ← tryAttr target "close"
  let hDoc ← tryAttr target "doctype"
  if (← tryAttr target "start_ns").isSome || (← tryAttr target "end_ns").isSome then setNs c target  -- read anyway: both are looked up in C too
  let start (tag : Value) (attrs : Array Value) : M Unit := do
    let tag ← universal tag
    let attrib ← if attrs.isEmpty then pure Value.unbound else
      let mut d := Dict.empty
      for i in [0:attrs.size / 2] do d ← dictSet d (← universal attrs[2 * i]!) attrs[2 * i + 1]!
      mkDict d
    match tb with
    | some t => discard <| tbStart t tag attrib
    | none => if let some h := hStart then discard <| call h #[tag, ← if attrib matches .unbound then mkDict Dict.empty else pure attrib]
  setH c Expat.hStart (← handler "start" fun a => do start a[0]! (← match a[1]! with | .list r => rdList r | _ => pure #[]))
  setH c Expat.hEnd (← handler "end" fun a => do
    match tb with
    | some t => discard <| tbEnd t
    | none => if let some h := hEnd then discard <| call h #[← universal a[0]!])
  let data (v : Value) : M Unit := do
    match tb with
    | some t => tbData t v
    | none => if let some h := hData then discard <| call h #[v]
  setH c Expat.hText (← handler "data" fun a => data a[0]!)
  -- what the parser does not know itself: only the entities matter
  setH c 12 (← handler "default" fun a => do
    let some s := a[0]!.text? | return
    if s.utf8ByteSize < 2 || !s.startsWith "&" then return
    let .dict ents := entity | return
    match ← dictGet? (← rdDict ents) (mkText ((s.drop 1).dropEnd 1).toString) with
    | some v => data v
    | none =>
      let p ← Expat.sync c
      raiseParse (Expat.code "UNDEFINED_ENTITY") (p.line + 1) p.col ("undefined entity " ++ (s.take 100).toString))
  c.modify ({ · with dflt := some 12, expand := true })
  if hComm.isSome then setComm c target hComm
  if hPi.isSome then setPi c target hPi
  setH c Expat.hStartDoctype (← handler "doctype" fun a => do
    let args := #[← universal a[0]!, ← universal a[2]!, ← universal a[1]!]
    match hDoc with
    | some h => discard <| call h args
    | none => if (← tryAttr (← self.get) "doctype").isSome then
        issue "RuntimeWarning" "The doctype() method of XMLParser is ignored.  Define doctype() method on the TreeBuilder target.")
  return { c, target, entity, close, self }

/-- Give data to the parser; its errors become `ParseError`. -/
def parse (v : Value) (p : Pars) (b : ByteArray) (final : Bool) : M Unit := do
  p.self.set v
  try
    Expat.feed p.c b final
    p.self.set .none
  catch e =>
    p.self.set .none
    let n := (← p.c.get).err
    -- otherwise the error comes from a handler
    if n != 0 && n != Expat.code "ABORTED" && isCls (typeOf e) Expat.errorT then
      let int (n : String) : M Int := do index (← getattr e n)
      raiseParse n (← int "lineno") (← int "offset") Expat.errors[n]!.2
    throw e

def finish (p : Pars) : M (Option Value) := do
  match ← builderOf p.target with
  | some t => return some (← t.get).root
  | none => return none

-- ============================================================
-- Classes
-- ============================================================

initialize do
  let t := elemT
  let sized (e : El) : El := if e.room == 0 then { e with room := 4 } else e
  regStatic t "__new__" fun a _ => do mkInst a[0]! ({} : El)
  reg t "__init__" fun a kw => do
    if a.size < 2 then typeError "Element() takes at least 1 argument (0 given)"
    if a.size > 3 then typeError s!"Element() takes at most 2 arguments ({a.size - 1} given)"
    let r ← el a[0]!
    let d ← attribArgs "Element" 1 (a.extract 1 a.size) kw
    if let .dict u := d then if (← rdDict u).live > 0 then r.modify fun e => sized { e with attrib := d }
    r.modify ({ · with tag := a[1]!, text := .none, tail := .none })
    return .none
  let field (n : String) (get : Cell El → M Value) (set : Cell El → Value → M Unit) : BaseIO Unit :=
    regGet t n (fun v => do get (← el v)) (some fun v x => do
      if x matches .unbound then raise "AttributeError" "can't delete element attribute"
      set (← el v) x)
  field "tag" (fun r => return (← r.get).tag) fun r x => r.modify ({ · with tag := x })
  field "text" (fun r => return (← r.get).text) fun r x => r.modify ({ · with text := x })
  field "tail" (fun r => return (← r.get).tail) fun r x => r.modify ({ · with tail := x })
  field "attrib" attribOf fun r x => do
    if !(x.prim matches .dict _) then typeError s!"attrib must be dict, not {← typeName x}"
    r.modify fun e => sized { e with attrib := x }
  let elArg (fn i : String) (v : Value) : M Unit := do
    if !(← isEl v) then typeError s!"{fn}() argument{i} must be xml.etree.ElementTree.Element, not {← typeName v}"
  regS t "append" "subelement, /" fun v a => do elArg "append" " 1" a[0]!; addKid (← el v) a[0]!; return .none
  regS t "clear" "" fun v _ => do
    (← el v).modify fun e => { e with text := .none, tail := .none, attrib := .unbound, kids := #[], room := 0 }
    return .none
  regS t "extend" "elements, /" fun v a => do
    let r ← el v
    let seq ← match a[0]! with
      | .list l => rdList l
      | .tuple l => pure l
      | x =>
        let it ← try getIter x catch e => if ← isExc e "TypeError" then typeError "'elements' must be an iterable" else throw e
        toArr it
    for k in seq do addKid r k
    return .none
  regS t "find" "path, namespaces=None" fun v a => do
    let ns := dUnb a[1]! .none
    if isPath a[0]! || !(ns matches .none) then return ← elementPath "find" #[v, a[0]!, ns]
    return ((← nextKid (← el v) a[0]! 0).map (·.2)).getD .none
  regS t "findtext" "path, default=None, namespaces=None" fun v a => do
    let ns := dUnb a[2]! .none
    let dflt := dUnb a[1]! .none
    if isPath a[0]! || !(ns matches .none) then return ← elementPath "findtext" #[v, a[0]!, dflt, ns]
    match ← nextKid (← el v) a[0]! 0 with
    | none => return dflt
    | some (_, k) => return match (← (← el k).get).text with | .none => .lit "" | x => x
  regS t "findall" "path, namespaces=None" fun v a => do
    let ns := dUnb a[1]! .none
    if isPath a[0]! || !(ns matches .none) then return ← elementPath "findall" #[v, a[0]!, ns]
    mkList (← allKids (← el v) a[0]! 0 #[])
  regS t "iterfind" "path, namespaces=None" fun v a => do elementPath "iterfind" #[v, a[0]!, dUnb a[1]! .none]
  regS t "get" "key, default=None" fun v a => do
    if let .dict d := (← (← el v).get).attrib.prim then if let some x ← dictGet? (← rdDict d) a[0]! then return x
    return dUnb a[1]! .none
  regS t "set" "key, value, /" fun v a => do
    if let .dict d := (← attribOf (← el v)).prim then dictSetR d a[0]! a[1]!
    return .none
  for n in ["items", "keys"] do
    regS t n "" fun v _ => do
      let .dict d := (← (← el v).get).attrib.prim | mkList #[]
      mkList (← toArr (← callMeth (.dict d) n #[]))
  let iter (v tag : Value) (texts : Bool) : M Value := do
    let st ← mkCell #[tag, .bool texts, v]
    mkIter "_element_iterator" (.fn (walk st) st)
  regS t "iter" "tag=None" fun v a => do
    discard <| el v
    iter v (match (dUnb a[0]! .none) with
      | x => match x.prim with
        | .str "*" => .none
        | .bytes b => if b.size == 1 && b[0]! == 42 then .none else x
        | _ => x) false
  regS t "itertext" "" fun v _ => do discard <| el v; iter v .none true
  regS t "insert" "index, subelement, /" fun v a => do
    let i ← ssize a[0]!
    elArg "insert" " 2" a[1]!
    (← el v).modify fun e =>
      let room := e.grown 1
      let n : Int := e.kids.size
      let i := (min n (if i < 0 then max 0 (i + n) else i)).toNat
      { e with room, kids := e.kids.insertIdx! i a[1]! }
    return .none
  regS t "makeelement" "tag, attrib, /" fun _ a => do mkEl a[0]! (← mkDict (← rdDict (← dictArg "makeelement" " 2" a[1]!)))
  regS t "remove" "subelement, /" fun v a => do
    elArg "remove" "" a[0]!
    let r ← el v
    let mut i := 0
    let mut found := false
    while !found do
      let some k := (← r.get).kids[i]? | break
      if ← (if (← k.is a[0]!) then pure true else eqv k a[0]!) then found := true else i := i + 1
    if !found then valueError "list.remove(x): x not in list"
    r.modify fun e => { e with kids := e.kids.eraseIdxIfInBounds i }
    return .none
  reg t "__repr__" fun a _ => do
    let v := a[0]!
    let e ← (← el v).get
    let s ← withReprGuard v "" (reprV e.tag)
    if s.isEmpty then raise "RuntimeError" s!"reentrant call inside {← qualName (typeOf v)}.__repr__"
    return mkText s!"<Element {s} at {← addrText v}>"
  regS t "__copy__" "" fun v _ => do
    let e ← (← el v).get
    let n ← mkEl e.tag e.attrib
    (← el n).modify fun x => { x with text := e.text, tail := e.tail, kids := e.kids, room := if e.kids.isEmpty then x.room else max 4 e.kids.size }
    return n
  regS t "__deepcopy__" "memo, /" fun v a => do
    let .dict m := a[0]!.prim | typeError s!"__deepcopy__() argument must be dict, not {← typeName a[0]!}"
    deepEl v a[0]! m
  regS t "__sizeof__" "" fun v _ => do
    let e ← (← el v).get
    return .int (56 + (if e.room == 0 then 0 else 64) + (if e.room > 4 then 8 * e.room else 0))
  regS t "__getstate__" "" fun v _ => do
    let e ← (← el v).get
    return .dict (← mkU (Dict.ofStrs [("tag", e.tag), ("_children", ← mkList e.kids),
      ("attrib", ← if e.attrib matches .unbound then mkDict Dict.empty else pure e.attrib), ("text", e.text), ("tail", e.tail)]))
  regS t "__setstate__" "state, /" fun v a => do
    let .dict d := a[0]! | typeError s!"Don't know how to unpickle \"{← reprV a[0]!}\" as an Element"
    let d ← rdDict d
    for k in d.keys do
      match k with
      | .str s | .wide s => if !["tag", "attrib", "text", "tail", "_children"].contains s then typeError s!"'{s}' is an invalid keyword argument for this function"
      | _ => typeError "keywords must be strings"
    let r ← el v
    let some tag := d.getStr? "tag" | typeError "tag may not be NULL"
    r.modify ({ · with tag, text := (d.getStr? "text").getD .none, tail := (d.getStr? "tail").getD .none })
    let attrib := d.getStr? "attrib"
    let kids := d.getStr? "_children"
    if attrib.isNone && kids.isNone then return .none
    if let some k := kids then
      let .list l := k.prim | typeError "'_children' is not a list"
      let l ← rdList l
      for x in l do if !(← isEl x) then notEl x
      r.modify fun e => { e with kids := l, room := max 4 l.size }
    r.modify fun e => { e with attrib := attrib.getD .unbound, room := max e.room 4 }
    return .none
  regS t "__len__" "" fun v _ => return .int (← (← el v).get).kids.size
  regS t "__bool__" "" fun v _ => do
    issue "DeprecationWarning" "Testing an element's truth value will always return True in future versions.  Use specific 'len(elem)' or 'elem is not None' test instead."
    return .bool ((← (← el v).get).kids.size > 0)
  regS t "__getitem__" "key, /" fun v a => do
    let r ← el v
    if let .slice x y z := a[0]! then
      let (x, y, z) ← sliceNums x y z
      let e ← r.get
      return ← mkList (pick e.kids (← sliceSpan x y z e.kids.size))
    let some i ← index? a[0]! | typeError "element indices must be integers"
    let e ← r.get
    let i := if i < 0 then i + e.kids.size else i
    if i < 0 then indexError "child index out of range"
    match e.kids[i.toNat]? with
    | some k => return k
    | none => indexError "child index out of range"
  -- one place, unbound to delete
  let assign (v key x : Value) : M Unit := do
    let r ← el v
    if let .slice start stop step := key then
      -- as in a list
      r.modify sized
      let (start, stop, step) ← sliceNums start stop step
      let key := .slice start stop step
      let new ← if x matches .unbound then pure #[] else
        let it ← try getIter x catch e => if ← isExc e "TypeError" then typeError "assignment expects an iterable" else throw e
        toArr it
      let l ← mkList (← r.get).kids
      if x matches .unbound then delitem l key else
        for k in new do if !(← isEl k) then notEl k
        setitem l key (← mkList new)
      if let .list l := l then
        let kids ← rdList l
        r.modify fun e => { e with room := e.grown (kids.size - e.kids.size), kids }
      return
    let some i ← index? key | typeError "element indices must be integers"
    let n := (← r.get).kids.size
    let i := if i < 0 then i + n else i
    if i < 0 || i ≥ n then indexError "child assignment index out of range"
    if x matches .unbound then r.modify fun e => { e with kids := e.kids.eraseIdxIfInBounds i.toNat }
    else
      if !(← isEl x) then notEl x
      r.modify fun e => { e with kids := e.kids.set! i.toNat x }
  regS t "__setitem__" "key, value, /" fun v a => do assign v a[0]! a[1]!; return .none
  regS t "__delitem__" "key, /" fun v a => do assign v a[0]! .unbound; return .none

  let t := treeT
  regStatic t "__new__" fun a _ => do mkInst a[0]! ({} : Tb)
  let sg := parseSig "element_factory=None, *, comment_factory=None, pi_factory=None, insert_comments=False, insert_pis=False"
  reg t "__init__" fun a kw => do
    let b ← bindSig "TreeBuilder" "TreeBuilder" sg (a.extract 1 a.size) kw
    let (cf, pf) ← factories.get
    let commF := match dUnb b[1]! .none with | .none => cf | f => f
    let piF := match dUnb b[2]! .none with | .none => pf | f => f
    let insComm ← optBool b[3]! false
    let insPi ← optBool b[4]! false
    (← payload Tb a[0]!).modify ({ · with elemF := dUnb b[0]! .none, commF, piF, insComm := insComm && !(commF matches .none), insPi := insPi && !(piF matches .none) })
    return .none
  regS t "start" "tag, attrs, /" fun v a => do
    discard <| dictArg "start" " 2" a[1]!
    tbStart (← payload Tb v) a[0]! a[1]!
  regS t "data" "data, /" fun v a => do tbData (← payload Tb v) a[0]!; return .none
  regS t "end" "tag, /" fun v _ => do tbEnd (← payload Tb v)
  regS t "comment" "text, /" fun v a => do tbOther (← payload Tb v) false a
  regS t "pi" "target, text=None, /" fun v a => do tbOther (← payload Tb v) true #[a[0]!, dUnb a[1]! .none]
  regS t "close" "" fun v _ => return (← (← payload Tb v).get).root

  let t := parserT
  regStatic t "__new__" fun a _ => do mkInst a[0]! (none : Option Pars)
  let sg := parseSig "*, target=None, encoding=None"
  reg t "__init__" fun a kw => do
    let b ← bindSig "XMLParser" "XMLParser" sg (a.extract 1 a.size) kw
    let enc ← match dUnb b[1]! .none with
      | .none => pure none
      | v => match v.prim with
        | .str s | .wide s =>
          if s.contains '\x00' then valueError "embedded null character"
          pure (some s)
        | _ => typeError s!"XMLParser() argument 'encoding' must be str or None, not {← typeName v}"
    let p ← newParser (dUnb b[0]! .none) enc
    (← payload (Option Pars) a[0]!).set (some p)
    return .none
  for (n, f) in [("entity", Pars.entity), ("target", Pars.target)] do
    regGet t n (member := true) fun v => return ((← (← payload (Option Pars) v).get).map f).getD .none
  regGet t "version" fun _ => return .lit "Expat 2.9.0"
  regS t "feed" "data, /" fun v a => do
    let p ← pars v
    let b ← match a[0]!.prim with
      | .str s | .wide s =>
        if !(← p.c.get).started then p.c.modify ({ · with encName := some "utf-8" })
        match ← callMeth a[0]! "encode" #[.lit "utf-8"] with | .bytes b => pure b | _ => encUtf8 s "strict"
      | _ => do pure (← (← needBuf a[0]!).bytes)
    if b.size > 0x7FFFFFFF then raise "OverflowError" "size does not fit in an int"
    parse v p b false
    return .none
  regS t "flush" "" fun v _ => do
    let p ← pars v
    p.c.modify ({ · with deferral := false })
    try parse v p .empty false finally p.c.modify ({ · with deferral := true })
    return .none
  regS t "close" "" fun v _ => do
    let p ← pars v
    parse v p .empty true
    match ← finish p with
    | some r => return r
    | none => match p.close with | some f => call f #[] | none => return .none
  regS t "_parse_whole" "file, /" fun v a => do
    let p ← pars v
    let rd ← getattr a[0]! "read"
    repeat
      let b ← match ← call rd #[.int 65536] with
        | .bytes b => pure b
        | .str s | .wide s => match ← callMeth (mkText s) "encode" #[.lit "utf-8", .lit "surrogatepass"] with | .bytes b => pure b | _ => encUtf8 s "surrogatepass"
        | _ => pure .empty
      if b.isEmpty then break
      parse v p b false
    parse v p .empty true
    return (← finish p).getD .none
  regS t "_setevents" "events_queue, events_to_report=None, /" fun v a => do
    let p ← pars v
    let some t ← builderOf p.target | typeError "event handling only supported for ElementTree.TreeBuilder targets"
    let f ← getattr a[0]! "append"
    t.modify ({ · with events := some f, evStart := none, evEnd := none, evStartNs := none, evEndNs := none, evComm := none, evPi := none })
    let report := dUnb a[1]! .none
    if report matches .none then
      t.modify ({ · with evEnd := some (.lit "end") })
      return .none
    let it ← try getIter report catch e => if ← isExc e "TypeError" then typeError "events must be a sequence" else throw e
    for x in ← toArr it do
      let name ← match x.prim with
        | .str s | .wide s => pure s
        | .bytes b => pure (String.ofList (b.toList.map fun c => Char.ofNat c.toNat))
        | _ => valueError "invalid events sequence"
      match name with
      | "start" => t.modify ({ · with evStart := some x })
      | "end" => t.modify ({ · with evEnd := some x })
      | "start-ns" => t.modify ({ · with evStartNs := some x }); setNs p.c p.target
      | "end-ns" => t.modify ({ · with evEndNs := some x }); setNs p.c p.target
      | "comment" => t.modify ({ · with evComm := some x }); setComm p.c p.target none
      | "pi" => t.modify ({ · with evPi := some x }); setPi p.c p.target none
      | _ => valueError s!"unknown event '{name}'"
    return .none

  defMod "_elementtree" do
    discard <| (← importHook.get) "copy"
    discard <| (← importHook.get) "xml.etree.ElementPath"
    let sub (a : Array Value) (kw : Kw) : M Value := do
      if a.size < 2 then typeError s!"SubElement() takes at least 2 arguments ({a.size} given)"
      if a.size > 3 then typeError s!"SubElement() takes at most 3 arguments ({a.size} given)"
      if !(← isEl a[0]!) then typeError s!"SubElement() argument 1 must be xml.etree.ElementTree.Element, not {← typeName a[0]!}"
      let e ← mkEl a[1]! (← attribArgs "SubElement" 2 a kw)
      addKid (← el a[0]!) e
      return e
    return [("ParseError", parseErrorT), ("Element", elemT), ("TreeBuilder", treeT), ("XMLParser", parserT),
      ("SubElement", .bi "SubElement" 0 (← mkU ({ fn := sub, owner := .lit "_elementtree" } : NFn))),
      ← fnS "_elementtree" "_set_factories" "comment_factory, pi_factory, /" fun a => do
        for (v, n) in [(a[0]!, "Comment"), (a[1]!, "PI")] do
          if !(v matches .none) && !(← isCallable v) then typeError s!"{n} factory must be callable, not {← typeName v}"
        let (x, y) ← factories.get
        factories.set (a[0]!, a[1]!)
        return .tuple #[x, y]]

end LeanPython.VM.Etree
