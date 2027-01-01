import LeanPython.VM.KernelClientRunModel
import LeanPython.VM.KernelCalls
set_option autoImplicit false
/-! **What a call reads, listed by a program and not by hand.** For the functions of a module made of `return`, `xs.append(e)`, integers, `+`, `len(xs)`, `xs[i]` and calls of the functions written before, `Entry.asks` lists the steps of a call and every answer of C that it reads (but what it reads in a list: that is what has to be proved), in the order of the evaluator: as `steps` of `KernelClientRun.lean` does for one function.
The list is data: the statement says what it means of any machine, and a test goes through the same one in the interpreter. No predicate on worlds, no law. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M
namespace Asked

-- ------------------------------------------------------------
-- The programs
-- ------------------------------------------------------------

/-- Expressions. `nil` and `cons` are those of the arguments. The numbers are positions. -/
inductive Tm where
  | int (n : Int)
  | loc (i : Nat) (name : String) (p : Nat)
  | add (p : Nat) (a b : Tm)
  | len (p : Nat) (n : Nm) (q : Nat) (a : Tm)
  | item (p : Nat) (a k : Tm)
  | call (p : Nat) (g : Nm) (q : Nat) (args : Tm)
  | nil
  | cons (a rest : Tm)
mutual
/-- What the compiler makes of it. -/
def Tm.code : Tm → E
  | .int n => .const (.int n)
  | .loc i n p => .loc i n p
  | .add p a b => .bin p .add a.code b.code
  | .len p n q a => .call p (.glob n q) #[a.code]
  | .item p a k => .sub p a.code k.code
  | .call p g q as => .call p (.glob g q) as.codes.toArray
  | .nil | .cons .. => .const .none
def Tm.codes : Tm → List E
  | .cons a r => a.code :: r.codes
  | _ => []
end
inductive Body where
  | ret (a : Tm)
  /-- `xs.append(a)`, then the rest. -/
  | push (p q : Nat) (xs : Tm) (app : Nm) (a : Tm) (rest : Body)
def Body.codes : Body → List S
  | .ret a => [.ret a.code]
  | .push p q xs app a rest => .expr (.meth p q xs.code app #[a.code]) :: rest.codes
/-- A function: its name, its body, and the positions of its statements. -/
structure Fun where
  name : String
  body : Body
  lines : Array Nat
  susp : Bool
def Fun.code (f : Fun) : Block := .mk f.body.codes.toArray f.lines f.susp

-- ------------------------------------------------------------
-- The program that the compiler gave, read
-- ------------------------------------------------------------

def readAll (f : E → Option Tm) : List E → Option Tm
  | [] => some .nil
  | e :: l => (f e).bind fun a => (readAll f l).map (.cons a)
/-- An expression of the compiler, if it is one of these: the first argument bounds its depth. -/
def read : Nat → E → Option Tm
  | 0, _ => none
  | k + 1, e => match e with
    | .const (.int n) => some (.int n)
    | .loc i n p => some (.loc i n p)
    | .bin p .add a b => (read k a).bind fun a => (read k b).map (.add p a)
    | .call p (.glob n q) as => if n.s = "len" then match as with
      | ⟨[a]⟩ => (read k a).map (.len p n q)
      | _ => none
      else (readAll (read k) as.toList).map (.call p n q)
    | .sub p a j => (read k a).bind fun a => (read k j).map (.item p a)
    | _ => none
def readBody (k : Nat) : List S → Option Body
  | [.ret a] => (read k a).map .ret
  | .expr (.meth p q xs app ⟨[a]⟩) :: l => (read k xs).bind fun xs => (read k a).bind fun a => (readBody k l).map (.push p q xs app a)
  | _ => none
/-- The function of this name, if its body is one of these. -/
def Fun.read (name : String) : Block → Option Fun
  | .mk ss lines susp => (readBody 64 ss.toList).map fun b => ⟨name, b, lines, susp⟩

theorem readAll_codes {f : E → Option Tm} (right : ∀ e t, f e = some t → t.code = e) : ∀ {l : List E} {t : Tm}, readAll f l = some t → t.codes = l
  | [], _, h => by cases h; rfl
  | e :: l, t, h => by
    simp only [readAll, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, one, r, more, rfl⟩ := h
    simp only [Tm.codes, right e a one, readAll_codes right more]
theorem read_code : ∀ (k : Nat) (e : E) (t : Tm), read k e = some t → t.code = e
  | 0, _, _, h => by cases h
  | k + 1, e, t, h => by
    have ih := read_code k
    unfold read at h
    split at h
    · cases h; rfl
    · cases h; rfl
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, one, b, two, rfl⟩ := h
      simp only [Tm.code, ih _ _ one, ih _ _ two]
    · split at h
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨a, one, rfl⟩ := h
          simp only [Tm.code, ih _ _ one]
        · cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨a, all, rfl⟩ := h
        simp only [Tm.code, readAll_codes ih all]
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, one, b, two, rfl⟩ := h
      simp only [Tm.code, ih _ _ one, ih _ _ two]
    · cases h
theorem readBody_codes (k : Nat) : ∀ (l : List S) (b : Body), readBody k l = some b → b.codes = l := by
  intro l
  fun_induction readBody k l with
  | case1 a => intro b h; obtain ⟨t, one, rfl⟩ := Option.map_eq_some_iff.1 h; simp only [Body.codes, read_code k _ _ one]
  | case2 p q xs app a l ih =>
    intro b h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, one, y, two, r, more, rfl⟩ := h
    simp only [Body.codes, read_code k _ _ one, read_code k _ _ two, ih _ more]
  | case3 => intro b h; cases h
/-- **The reading is not trusted**: what it gives has this very code. -/
theorem Fun.read_code {name : String} {b : Block} {f : Fun} (h : Fun.read name b = some f) : f.code = b := by
  obtain ⟨ss, lines, susp⟩ := b
  obtain ⟨b, one, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Fun.code, readBody_codes 64 _ _ one]

-- ------------------------------------------------------------
-- What a call gives
-- ------------------------------------------------------------

/-- An integer, or one of the lists that are told, by its number. -/
inductive Item where
  | int (n : Int)
  | list (i : Nat)
deriving Inhabited
def Item.value (ρ : Nat → U) : Item → Value
  | .int n => .int n
  | .list i => .list (ρ i)
/-- What the lists hold. -/
abbrev Lists := Nat → Array Item
def Lists.push (h : Lists) (i : Nat) (x : Item) : Lists := fun j => if j = i then (h i).push x else h j
/-- The meaning of a function: its value and the lists after, where it has one. -/
abbrev Meaning := List Item → Lists → Option (Item × Lists)
/-- How many lists are told. -/
abbrev Scope := Nat

mutual
def Tm.run (n : Scope) (T : Nm → Option Meaning) (env : List Item) : Tm → Lists → Option (Item × Lists)
  | .int m, h => some (.int m, h)
  | .loc i _ _, h => env[i]?.map (·, h)
  | .add _ a b, h => (a.run n T env h).bind fun (x, h) => (b.run n T env h).bind fun (y, h) => match x, y with
    | .int i, .int j => some (.int (i + j), h)
    | _, _ => none
  | .len _ _ _ a, h => (a.run n T env h).bind fun (x, h) => match x with
    | .list i => if i < n then some (.int (h i).size, h) else none
    | _ => none
  | .item _ a k, h => (a.run n T env h).bind fun (x, h) => (k.run n T env h).bind fun (y, h) => match x, y with
    | .list i, .int j => if i < n then (spot j (h i).size).map fun m => ((h i)[m]!, h) else none
    | _, _ => none
  | .call _ g _ as, h => (T g).bind fun f => (as.runs n T env h).bind fun (vs, h) => f vs h
  | .nil, _ | .cons .., _ => none
def Tm.runs (n : Scope) (T : Nm → Option Meaning) (env : List Item) : Tm → Lists → Option (List Item × Lists)
  | .nil, h => some ([], h)
  | .cons a r, h => (a.run n T env h).bind fun (x, h) => (r.runs n T env h).bind fun (vs, h) => some (x :: vs, h)
  | _, _ => none
end
def Body.run (n : Scope) (T : Nm → Option Meaning) (env : List Item) : Body → Lists → Option (Item × Lists)
  | .ret a, h => a.run n T env h
  | .push _ _ xs app a rest, h => (xs.run n T env h).bind fun (x, h) => (a.run n T env h).bind fun (v, h) => match x with
    | .list i => if i < n ∧ (h i).size < 0x20000 ∧ app.h = appendH then rest.run n T env (h.push i v) else none
    | _ => none

-- ------------------------------------------------------------
-- What it reads
-- ------------------------------------------------------------

/-- An answer that is read. -/
inductive Look where
  | depth (d : Nat) | room (d : Nat) | untraced
  /-- The flag, where the evaluator looks at it between two steps; and after the end of a value. -/
  | quiet | down
  | closed | stack
  | slot (fr : Frame) (i : Nat) (v : Value)
  | name (fr : Frame) (n : Nm) (v : Value)
  /-- The record of `len`. -/
  | counts (q : U)
  | noArgs (f : Value) (n : Nat)
  | usual (f : U) (args : Array Value)
  /-- The frame that is made has this code, and its variables stand in none of these lists. -/
  | code (fr : Frame) (f : Fun) | fresh (fr : Frame) (lists : List U)
  | plain (fr : Frame) | clean (fr : Frame)
/-- A step of which nothing is asked. -/
inductive Move where
  | depth (d : Nat) | enter (fr : Frame) | pos (n : Nat) | quiet | down | stack | name (fr : Frame) (n : Nm) | args (f : Value) (n : Nat) | none | leave (fr : Frame) | drop (fr : Frame)
/-- The steps of a call: a tree, for what follows speaks of the frame that was made. `no`: this program has no such list. -/
inductive Acts where
  | done | no
  | look (l : Look) (k : Acts)
  | move (m : Move) (k : Acts)
  | push (r : U) (v : Value) (k : Acts)
  | opened (f : U) (args : Array Value) (k : Frame → Acts)

/-- What surrounds a call: the lists that are told, and the cell of the record of `len`, with its tag. -/
structure Ctx where
  n : Scope
  ρ : Nat → U
  tag : String
  len : U
def Ctx.lists (C : Ctx) : List U := (List.range C.n).map C.ρ

/-- The steps of a call, and then `k` of its value and of the lists. -/
abbrev Steps := List Item → Lists → (Item → Lists → Acts) → Acts
/-- A function of the module: its cell, its steps where the depth is `d`, and its meaning. -/
structure Entry where
  ref : U
  asks : Nat → Steps
  means : Meaning
def quiet (k : Acts) : Acts := .look .quiet (.move .quiet k)
/-- What stands before a call: the position, the flag, the stack. -/
def ready (p : Nat) (k : Acts) : Acts := .move (.pos p) (quiet (.look .stack (.move .stack k)))

section
variable (C : Ctx) (T : Nm → Option Entry) (fr : Frame) (d : Nat) (env : List Item)
mutual
/-- The steps of an expression in the frame `fr`, from the lists `h`. -/
def Tm.asks : Tm → Lists → (Item → Lists → Acts) → Acts
  | .int m, h, k => k (.int m) h
  | .loc i _ _, h, k => match env[i]? with
    | some x => .look (.slot fr i (x.value C.ρ)) (k x h)
    | none => .no
  | .add _ a b, h, k => a.asks h fun x h => b.asks h fun y h => match x, y with
    | .int i, .int j => k (.int (i + j)) h
    | _, _ => .no
  | .len p n _ a, h, k => .look (.name fr n (.bi C.tag 0 C.len)) (.move (.name fr n) (.look (.counts C.len) (a.asks h fun x h => match x with
    | .list i => if i < C.n then ready p (k (.int (h i).size) h) else .no
    | _ => .no)))
  | .item p a j, h, k => a.asks h fun x h => j.asks h fun y h => match x, y with
    | .list i, .int j => if i < C.n then match spot j (h i).size with
      | some m => if 0 ≤ j then k (h i)[m]! h else .move (.pos p) (k (h i)[m]! h)
      | none => .no
      else .no
    | _, _ => .no
  | .call p g _ as, h, k => match T g with
    | some f => .look (.name fr g (.func f.ref)) (.move (.name fr g) (.look (.noArgs (.func f.ref) (as.codes.length + 4)) (.move (.args (.func f.ref) (as.codes.length + 4))
        (as.allAsks h fun vs h => ready p (f.asks d vs h k)))))
    | none => .no
  | .nil, _, _ | .cons .., _, _ => .no
/-- Of the arguments, from the first to the last. -/
def Tm.allAsks : Tm → Lists → (List Item → Lists → Acts) → Acts
  | .nil, h, k => k [] h
  | .cons a r, h, k => a.asks h fun x h => r.allAsks h fun vs h => k (x :: vs) h
  | _, _, _ => .no
end
/-- Those of the statements, from the one of number `i`. -/
def Body.asks (lines : Array Nat) : Body → Nat → Lists → (Item → Lists → Acts) → Acts
  | .ret a, i, h, k => quiet (.move (.pos lines[i]!) (a.asks C T fr d env h fun x h => quiet (k x h)))
  | .push _ q xs app a rest, i, h, k => quiet (.move (.pos lines[i]!) (xs.asks C T fr d env h fun x h => .move (.pos q) (quiet (.look .closed (a.asks C T fr d env h fun v h => match x with
    | .list j => if j < C.n ∧ (h j).size < 0x20000 ∧ app.h = appendH then .push (C.ρ j) (v.value C.ρ) (.move .none (.look .down (.move .down (rest.asks lines (i + 1) (h.push j v) k)))) else .no
    | _ => .no)))))
end
/-- Those of a call of `f`, whose cell is `r`, from the question whether the call is a usual one to the end of its frame. -/
def Fun.asks (C : Ctx) (T : Nm → Option Entry) (f : Fun) (r : U) (d : Nat) : Steps := fun vs h k =>
  let args := (vs.map (·.value C.ρ)).toArray
  .look (.usual r args) (.opened r args fun fr => .look (.fresh fr C.lists) (.look (.code fr f) (.look (.depth d) (.look (.room d) (.move (.depth (d + 1)) (.move (.enter fr) (.look .untraced
    (f.body.asks C T fr (d + 1) vs f.lines 0 h fun x h => quiet (.move (.depth d) (.look (.plain fr) (.move (.pos fr.callPos) (.move (.leave fr) (.look (.clean fr) (.move (.drop fr) (k x h)))))))))))))))
/-- The functions of a module, the last one first: each may call those after it in this list, which were written before it. -/
def table (C : Ctx) : List (Fun × U) → Nm → Option Entry
  | [], _ => none
  | (f, r) :: l, n => if n.s = f.name then some ⟨r, f.asks C (table C l) r, fun vs h => f.body.run C.n (fun n => (table C l n).map Entry.means) vs h⟩ else table C l n

-- ------------------------------------------------------------
-- What it says of a machine
-- ------------------------------------------------------------

section
variable {W : Type} (p : CallPrims W)
/-- The answer is that one, in the world `w`. -/
def Look.true_ (w : W) : Look → Prop
  | .depth d => (p.deep w).1 = d
  | .room d => d < (p.limit w).1
  | .untraced => (p.tracing w).1 = false
  | .quiet => (p.attending w).1 = false
  | .down => (p.hailed w).1 = false
  | .closed => (p.listOpen w).1 = false
  | .stack => (p.stackLow w).1 = false
  | .slot fr i v => (p.get fr i w).1 = v
  | .name fr n v => (Any.found p fr.globals fr.builtins n w).1 = v
  | .counts q => ∃ g, (p.rdFn q w).1.one = some (lenOne g)
  | .noArgs f n => (p.args f n w).1 = #[]
  | .usual f args => (p.usual f args w).1 = true
  | .code fr f => fr.code.body = f.code
  | .fresh fr lists => fr.locals.ref ∉ lists
  | .plain fr => (p.frameObj fr w).1 = false
  | .clean fr => (p.dropped fr w).1 = .clean
/-- The world after. -/
noncomputable def Move.after (w : W) : Move → W
  | .depth d => p.deepen d w
  | .enter fr => p.enter fr w
  | .pos n => p.setPos n w
  | .quiet => (p.attending w).2
  | .down => (p.hailed w).2
  | .stack => (p.stackLow w).2
  | .name fr n => (Any.found p fr.globals fr.builtins n w).2
  | .args f n => (p.args f n w).2
  | .none => p.endNone w
  | .leave fr => p.leave fr w
  | .drop fr => (p.dropped fr w).2
/-- **Every answer that is read from `w` on is the one of the list**, each in the world that the steps before it lead to. -/
def Along : Acts → W → Prop
  | .done, _ => True
  | .no, _ => False
  | .look l k, w => l.true_ p w ∧ Along k w
  | .move m k, w => Along k (m.after p w)
  | .push r v k, w => ∀ t, p.push r v w t → Along k t
  | .opened f args k, w => Along (k (p.opened f args w).1) (p.opened f args w).2
/-- The lists hold these items, and nothing is owed on them. -/
def Told (C : Ctx) (h : Lists) (w : W) : Prop := ∀ i < C.n, p.due (C.ρ i) w = false ∧ p.content (C.ρ i) w = (h i).map (·.value C.ρ)
end
/-- The lists are so many cells, and none of them is one of the three where the interpreter writes at each call. -/
structure Ctx.Own (C : Ctx) : Prop where
  once : ∀ i < C.n, ∀ j < C.n, C.ρ i = C.ρ j → i = j
  none_ : ∀ i < C.n, C.ρ i ≠ depth.ref ∧ C.ρ i ≠ curFrame.ref ∧ C.ρ i ≠ curPos.ref

/-- **For every module of this kind, every function of it and every call that has a meaning**, with as many arguments as parameters and no call but of functions written before: if the answers that the call reads are those that `Entry.asks` lists, `callFunc` gives what the function means, and the lists hold what it says.
Supposed besides: `WorldMemory`, and that the lists are as told where the call begins. **No step says what a list holds after the start**, and the list of the steps is made from the meaning of what came before, never read from the world. An argument of a call inside may be a length or an item that the meaning computed: what is supposed there is that the new frame holds the arguments that it was given. That the evaluator computed these very ones is for the proof. -/
def CallStatement : Prop :=
  WorldMemory → ∀ {C : Ctx} {fs : List (Fun × U)} {n : Nm} {f : Entry} {d : Nat} {vs : List Item} {h : Lists} {w : World}, C.Own → table C fs n = some f → Told realPrims C h w →
  Along realPrims (f.asks d vs h fun _ _ => .done) w →
  ∃ x h' t, f.means vs h = some (x, h') ∧ view (callFunc f.ref (vs.map (·.value C.ρ)).toArray #[]) w = .ok (x.value C.ρ) t ∧ Told realPrims C h' t
end Asked
end LeanPython.VM.Kernel
