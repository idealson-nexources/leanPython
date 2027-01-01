import LeanPython.VM.KernelClientRunModel
import LeanPython.VM.KernelCalls
import LeanPython.VM.KernelDivide
set_option autoImplicit false
/-! **What a call reads, listed by a program and not by hand.** For the functions of a module made of `return`, `xs.append(e)`, `if` on one comparison of two integers, `v = e` for a variable of the function, integers, `+`, `-`, `*`, `//`, `%`, `-e`, the six comparisons of two integers, `len(xs)`, `xs[i]`, `[a, b]` and calls of the functions written before, `Entry.asks` lists the steps of a call and every answer of C that it reads (but what it reads in a list: that is what has to be proved), in the order of the evaluator. Besides these, facts of the memory, which the call does not read: where a variable is written, unless it is an integer in place, that its cell is none of the lists (`free`), and that the cell of a new list is none that is known (`new`). `v += e` and `a = b = e` are not among these programs. (`KernelClientRun.lean` has such a list for one function, written by hand.)
The list is data: the statement says what it means of any machine, and a test goes through the same one in the interpreter. No predicate on worlds, no law. `docs/kernel.md`. -/
namespace LeanPython.VM.Kernel
open M
open LeanPython.AST (BinOp CmpOp UnaryOp)
namespace Asked

-- ------------------------------------------------------------
-- The programs
-- ------------------------------------------------------------

/-- Expressions. `nil` and `cons` are those of the arguments. The numbers are positions. -/
inductive Tm where
  | int (n : Int)
  | loc (i : Nat) (name : String) (p : Nat)
  /-- `+`, `-`, `*`. -/
  | arith (p : Nat) (op : BinOp) (a b : Tm)
  /-- `//` and `%`. -/
  | div (p : Nat) (op : BinOp) (a b : Tm)
  | neg (p : Nat) (a : Tm)
  /-- One of the six comparisons, where its value is wanted. -/
  | cmp (p : Nat) (op : CmpOp) (a b : Tm)
  | len (p : Nat) (n : Nm) (q : Nat) (a : Tm)
  | item (p : Nat) (a k : Tm)
  | call (p : Nat) (g : Nm) (q : Nat) (args : Tm)
  /-- `[a, b, …]`: a new list. -/
  | list (as : Tm)
  | nil
  | cons (a rest : Tm)
mutual
/-- What the compiler makes of it. -/
def Tm.code : Tm → E
  | .int n => .const (.int n)
  | .loc i n p => .loc i n p
  | .arith p op a b => .bin p op a.code b.code
  | .div p op a b => .bin p op a.code b.code
  | .neg p a => .un p .uSub a.code
  | .cmp p op a b => .cmp p a.code #[(op, b.code)]
  | .len p n q a => .call p (.glob n q) #[a.code]
  | .item p a k => .sub p a.code k.code
  | .call p g q as => .call p (.glob g q) as.codes.toArray
  | .list as => .list as.codes.toArray
  | .nil | .cons .. => .const .none
def Tm.codes : Tm → List E
  | .cons a r => a.code :: r.codes
  | _ => []
end
/-- The statements of a block. -/
inductive Body where
  /-- No statement is left. -/
  | done
  | ret (a : Tm)
  /-- `xs.append(a)`, then the rest. -/
  | push (p q : Nat) (xs : Tm) (app : Nm) (a : Tm) (rest : Body)
  /-- `v = a`, for the variable of number `i`, then the rest. -/
  | put (i : Nat) (a : Tm) (rest : Body)
  /-- `if a op b: yes else: no`, then the rest. Each block has the positions of its statements. -/
  | cond (p : Nat) (op : CmpOp) (a b : Tm) (yes : Body) (ys : Array Nat) (yu : Bool) (no : Body) (ns : Array Nat) (nu : Bool) (rest : Body)
def Body.codes : Body → List S
  | .done => []
  | .ret a => [.ret a.code]
  | .push p q xs app a rest => .expr (.meth p q xs.code app #[a.code]) :: rest.codes
  | .put i a rest => .assign #[.loc i] a.code :: rest.codes
  | .cond p op a b yes ys yu no ns nu rest => .ite (.cmp p a.code #[(op, b.code)]) (.mk yes.codes.toArray ys yu) (.mk no.codes.toArray ns nu) :: rest.codes
/-- A function: its name, its body, and the positions of its statements. -/
structure Fun where
  name : String
  body : Body
  lines : Array Nat
  susp : Bool
def Fun.code (f : Fun) : Block := .mk f.body.codes.toArray f.lines f.susp

/-- A function without what its meaning does not depend on: positions, names of variables, and the hashes of the names of functions, which are others in each process (that of `append` is kept: the meaning tests it). Equal ones mean the same (`Fun.bare_run`), but do not read the same answers: a statement says `f.bare = …` of a function `f`, and lists the answers of `f`. -/
def Tm.bare : Tm → Tm
  | .int n => .int n
  | .loc i _ _ => .loc i "" 0
  | .arith _ op a b => .arith 0 op a.bare b.bare
  | .div _ op a b => .div 0 op a.bare b.bare
  | .neg _ a => .neg 0 a.bare
  | .cmp _ op a b => .cmp 0 op a.bare b.bare
  | .len _ n _ a => .len 0 ⟨n.s, 0⟩ 0 a.bare
  | .item _ a k => .item 0 a.bare k.bare
  | .call _ g _ as => .call 0 ⟨g.s, 0⟩ 0 as.bare
  | .list as => .list as.bare
  | .nil => .nil
  | .cons a r => .cons a.bare r.bare
def Body.bare : Body → Body
  | .done => .done
  | .ret a => .ret a.bare
  | .push _ _ xs app a rest => .push 0 0 xs.bare app a.bare rest.bare
  | .put i a rest => .put i a.bare rest.bare
  | .cond _ op a b yes _ _ no _ _ rest => .cond 0 op a.bare b.bare yes.bare #[] false no.bare #[] false rest.bare
def Fun.bare (f : Fun) : Fun := ⟨f.name, f.body.bare, #[], false⟩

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
    | .bin p op a b => if threeOps op then (read k a).bind fun a => (read k b).map (.arith p op a) else if divides op then (read k a).bind fun a => (read k b).map (.div p op a) else none
    | .un p .uSub a => (read k a).map (.neg p)
    | .cmp p a ⟨[(op, b)]⟩ => if ordered op then (read k a).bind fun a => (read k b).map (.cmp p op a) else none
    | .call p (.glob n q) as => if n.s = "len" then match as with
      | ⟨[a]⟩ => (read k a).map (.len p n q)
      | _ => none
      else (readAll (read k) as.toList).map (.call p n q)
    | .sub p a j => (read k a).bind fun a => (read k j).map (.item p a)
    | .list es => (readAll (read k) es.toList).map .list
    | _ => none
/-- The statements of a block: the first argument bounds their number, and the depth of blocks and expressions. -/
def readBody : Nat → List S → Option Body
  | 0, _ => none
  | k + 1, l => match l with
    | [] => some .done
    | [.ret a] => (read k a).map .ret
    | .expr (.meth p q xs app ⟨[a]⟩) :: l => (read k xs).bind fun xs => (read k a).bind fun a => (readBody k l).map (.push p q xs app a)
    | .assign ⟨[.loc i]⟩ a :: l => (read k a).bind fun a => (readBody k l).map (.put i a)
    | .ite (.cmp p a ⟨[(op, b)]⟩) (.mk ⟨yes⟩ ys yu) (.mk ⟨no⟩ ns nu) :: l => if ordered op then (read k a).bind fun a => (read k b).bind fun b =>
        (readBody k yes).bind fun yes => (readBody k no).bind fun no => (readBody k l).map (.cond p op a b yes ys yu no ns nu)
      else none
    | _ => none
/-- The function of this name, if its body is one of these. -/
def Fun.read (name : String) : Block → Option Fun
  | .mk ss lines susp => (readBody 256 ss.toList).map fun b => ⟨name, b, lines, susp⟩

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
    · split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨a, one, b, two, rfl⟩ := h
        simp only [Tm.code, ih _ _ one, ih _ _ two]
      · split at h
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨a, one, b, two, rfl⟩ := h
          simp only [Tm.code, ih _ _ one, ih _ _ two]
        · cases h
    · obtain ⟨a, one, rfl⟩ := Option.map_eq_some_iff.1 h; simp only [Tm.code, ih _ _ one]
    · split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨a, one, b, two, rfl⟩ := h
        simp only [Tm.code, ih _ _ one, ih _ _ two]
      · cases h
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
    · obtain ⟨a, all, rfl⟩ := Option.map_eq_some_iff.1 h; simp only [Tm.code, readAll_codes ih all]
    · cases h
theorem readBody_codes : ∀ (k : Nat) (l : List S) (b : Body), readBody k l = some b → b.codes = l
  | 0, _, _, h => by cases h
  | k + 1, l, b, h => by
    have ih := readBody_codes k
    unfold readBody at h
    split at h
    · cases h; rfl
    · obtain ⟨t, one, rfl⟩ := Option.map_eq_some_iff.1 h; simp only [Body.codes, read_code k _ _ one]
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, one, y, two, r, more, rfl⟩ := h
      simp only [Body.codes, read_code k _ _ one, read_code k _ _ two, ih _ _ more]
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨x, one, r, more, rfl⟩ := h
      simp only [Body.codes, read_code k _ _ one, ih _ _ more]
    · split at h
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨x, one, y, two, c, three, d, four, r, more, rfl⟩ := h
        simp only [Body.codes, read_code k _ _ one, read_code k _ _ two, ih _ _ three, ih _ _ four, ih _ _ more]
      · cases h
    · cases h
/-- **The reading is not trusted**: what it gives has this very code. -/
theorem Fun.read_code {name : String} {b : Block} {f : Fun} (h : Fun.read name b = some f) : f.code = b := by
  obtain ⟨ss, lines, susp⟩ := b
  obtain ⟨b, one, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [Fun.code, readBody_codes 256 _ _ one]

-- ------------------------------------------------------------
-- What a call gives
-- ------------------------------------------------------------

/-- An integer, a truth value, or one of the lists that are told, by its number. -/
inductive Item where
  | int (n : Int)
  | bool (b : Bool)
  | list (i : Nat)
deriving Inhabited
def Item.value (ρ : Nat → U) : Item → Value
  | .int n => .int n
  | .bool b => .bool b
  | .list i => .list (ρ i)
/-- How many lists are told, and what each holds. -/
structure Lists where
  n : Nat
  has : Nat → Array Item
instance : CoeFun Lists fun _ => Nat → Array Item := ⟨Lists.has⟩
def Lists.push (h : Lists) (i : Nat) (x : Item) : Lists := ⟨h.n, fun j => if j = i then (h i).push x else h j⟩
/-- One more list, whose number is the next one. -/
def Lists.new (h : Lists) (xs : List Item) : Lists := ⟨h.n + 1, fun j => if j = h.n then xs.toArray else h j⟩
/-- Every list that is named, by the arguments or within a list, is one of those that are told. A number that is not there yet may be that of a list which the call makes, and then `CallStatement` supposes what never is. This asks more than that: a list that is merely not told is refused too. Only `call_together` needs it. -/
def Lists.Within (h : Lists) (vs : List Item) : Prop := (∀ i, .list i ∈ vs → i < h.n) ∧ ∀ j < h.n, ∀ i, .list i ∈ h j → i < h.n
/-- The meaning of a function: its value and the lists after, where it has one. -/
abbrev Meaning := List Item → Lists → Option (Item × Lists)
/-- The variables of a function: the arguments are the first ones. -/
abbrev Env := Nat → Option Item
def Env.of (vs : List Item) : Env := fun i => vs[i]?
def Env.put (env : Env) (i : Nat) (x : Item) : Env := fun j => if j = i then some x else env j

mutual
def Tm.run (T : Nm → Option Meaning) (env : Env) : Tm → Lists → Option (Item × Lists)
  | .int m, h => some (.int m, h)
  | .loc i _ _, h => (env i).map (·, h)
  | .arith _ op a b, h => (a.run T env h).bind fun (x, h) => (b.run T env h).bind fun (y, h) => match x, y with
    | .int i, .int j => if threeOps op then some (.int (intArith op i j), h) else none
    | _, _ => none
  | .div _ op a b, h => (a.run T env h).bind fun (x, h) => (b.run T env h).bind fun (y, h) => match x, y with
    | .int i, .int j => if divides op ∧ j ≠ 0 then some (.int (divArith op i j), h) else none
    | _, _ => none
  | .neg _ a, h => (a.run T env h).bind fun (x, h) => match x with
    | .int i => some (.int (-i), h)
    | _ => none
  | .cmp _ op a b, h => (a.run T env h).bind fun (x, h) => (b.run T env h).bind fun (y, h) => match x, y with
    | .int i, .int j => if ordered op then some (.bool (intTest op i j), h) else none
    | _, _ => none
  | .len _ _ _ a, h => (a.run T env h).bind fun (x, h) => match x with
    | .list i => if i < h.n then some (.int (h i).size, h) else none
    | _ => none
  | .item _ a k, h => (a.run T env h).bind fun (x, h) => (k.run T env h).bind fun (y, h) => match x, y with
    | .list i, .int j => if i < h.n then (spot j (h i).size).map fun m => ((h i)[m]!, h) else none
    | _, _ => none
  | .call _ g _ as, h => (T g).bind fun f => (as.runs T env h).bind fun (vs, h) => f vs h
  | .list as, h => (as.runs T env h).bind fun (vs, h) => if vs.length ≤ 0x20000 then some (.list h.n, h.new vs) else none
  | .nil, _ | .cons .., _ => none
def Tm.runs (T : Nm → Option Meaning) (env : Env) : Tm → Lists → Option (List Item × Lists)
  | .nil, h => some ([], h)
  | .cons a r, h => (a.run T env h).bind fun (x, h) => (r.runs T env h).bind fun (vs, h) => some (x :: vs, h)
  | _, _ => none
end
/-- A block: the value that it returns, if it returns; the variables and the lists after. -/
def Body.run (T : Nm → Option Meaning) : Body → Env → Lists → Option (Option Item × Env × Lists)
  | .done, env, h => some (none, env, h)
  | .ret a, env, h => (a.run T env h).map fun (x, h) => (some x, env, h)
  | .push _ _ xs app a rest, env, h => (xs.run T env h).bind fun (x, h) => (a.run T env h).bind fun (v, h) => match x with
    | .list i => if i < h.n ∧ (h i).size < 0x20000 ∧ app.h = appendH then rest.run T env (h.push i v) else none
    | _ => none
  | .put i a rest, env, h => (a.run T env h).bind fun (x, h) => rest.run T (env.put i x) h
  | .cond _ op a b yes _ _ no _ _ rest, env, h => (a.run T env h).bind fun (x, h) => (b.run T env h).bind fun (y, h) => match x, y with
    | .int i, .int j => if ordered op then (if intTest op i j then yes.run T env h else no.run T env h).bind fun
      | (some v, e, h) => some (some v, e, h)
      | (none, e, h) => rest.run T e h
      else none
    | _, _ => none
/-- A function whose statements end without `return` gives `None`: it has no meaning here. -/
def Fun.run (T : Nm → Option Meaning) (f : Fun) : Meaning := fun vs h => (f.body.run T (.of vs) h).bind fun (x, _, h) => x.map (·, h)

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
  /-- The cell of a new list: it is this one, which is none of the others, nor one of the three where the interpreter writes at each call. -/
  | new (r c : U) (lists : List U)
  | name (fr : Frame) (n : Nm) (v : Value)
  /-- The record of `len`. -/
  | counts (q : U)
  | noArgs (f : Value) (n : Nat)
  | usual (f : U) (args : Array Value)
  /-- The frame that is made has this code, and its variables stand in none of these lists. -/
  | code (fr : Frame) (f : Fun) | fresh (fr : Frame) (lists : List U)
  | plain (fr : Frame) | clean (fr : Frame)
  /-- The variable of number `i` is not one that stands in one of these cells; where it is written, and where an integer is, if that one cannot be written in place. And its frame does not have its variables in one of them. -/
  | free (fr : Frame) (i : Nat) (lists : List U) | freeInt (fr : Frame) (i : Nat) (n : Int) (lists : List U)
/-- A step of which nothing is asked. -/
inductive Move where
  | depth (d : Nat) | enter (fr : Frame) | pos (n : Nat) | quiet | down | stack | name (fr : Frame) (n : Nm) | args (f : Value) (n : Nat) | none | leave (fr : Frame) | drop (fr : Frame)
  /-- An object is counted, for the collector. -/
  | tick
  /-- A variable is written. An integer is written over the one that stands there, if nothing else holds it. -/
  | put (fr : Frame) (i : Nat) (v : Value) | putInt (fr : Frame) (i : Nat) (n : Int)
/-- The steps of a call: a tree, for what follows speaks of the frame that was made. `no`: this program has no such list. -/
inductive Acts where
  | done | no
  | look (l : Look) (k : Acts)
  | move (m : Move) (k : Acts)
  | push (r : U) (v : Value) (k : Acts)
  | opened (f : U) (args : Array Value) (k : Frame → Acts)
  /-- A list is made of these items. -/
  | made (a : Array Value) (k : U → Acts)

/-- What surrounds a call: the cells of the lists, and the cell of the record of `len`, with its tag. -/
structure Ctx where
  /-- The cell of each list, by its number. Of a list that the call makes, the cell is the one that comes out when it is made: that is among the answers. So nothing is said of a call where a list that is no more gives its cell to a new one. -/
  ρ : Nat → U
  tag : String
  len : U
def Ctx.lists (C : Ctx) (h : Lists) : List U := (List.range h.n).map C.ρ

/-- The steps of a call, and then `k` of its value and of the lists. -/
abbrev Steps := List Item → Lists → (Item → Lists → Acts) → Acts
/-- A function of the module: its cell, its steps where the depth is `d`, and its meaning. -/
structure Entry where
  ref : U
  asks : Nat → Steps
  means : Meaning
def quiet (k : Acts) : Acts := .look .quiet (.move .quiet k)
/-- `<`, `>` and `==` are done where the two values are known; the others set the position first. Under `if` none does. -/
def atOnce : CmpOp → Bool | .lt | .gt | .eq => true | _ => false
/-- What stands before a call: the position, the flag, the stack. -/
def ready (p : Nat) (k : Acts) : Acts := .move (.pos p) (quiet (.look .stack (.move .stack k)))

section
variable (C : Ctx) (T : Nm → Option Entry) (fr : Frame) (d : Nat) (env : Env)
mutual
/-- The steps of an expression in the frame `fr`, from the lists `h`. -/
def Tm.asks : Tm → Lists → (Item → Lists → Acts) → Acts
  | .int m, h, k => k (.int m) h
  | .loc i _ _, h, k => match env i with
    | some x => .look (.slot fr i (x.value C.ρ)) (k x h)
    | none => .no
  | .arith _ op a b, h, k => a.asks h fun x h => b.asks h fun y h => match x, y with
    | .int i, .int j => if threeOps op then k (.int (intArith op i j)) h else .no
    | _, _ => .no
  | .div p op a b, h, k => a.asks h fun x h => b.asks h fun y h => match x, y with
    | .int i, .int j => if divides op ∧ j ≠ 0 then .move (.pos p) (quiet (k (.int (divArith op i j)) h)) else .no
    | _, _ => .no
  | .neg p a, h, k => a.asks h fun x h => match x with
    | .int i => .move (.pos p) (k (.int (-i)) h)
    | _ => .no
  | .cmp p op a b, h, k => a.asks h fun x h => b.asks h fun y h => match x, y with
    | .int i, .int j => if ordered op then if atOnce op then k (.bool (intTest op i j)) h else .move (.pos p) (k (.bool (intTest op i j)) h) else .no
    | _, _ => .no
  | .len p n _ a, h, k => .look (.name fr n (.bi C.tag 0 C.len)) (.move (.name fr n) (.look (.counts C.len) (a.asks h fun x h => match x with
    | .list i => if i < h.n then ready p (k (.int (h i).size) h) else .no
    | _ => .no)))
  | .item p a j, h, k => a.asks h fun x h => j.asks h fun y h => match x, y with
    | .list i, .int j => if i < h.n then match spot j (h i).size with
      | some m => if 0 ≤ j then k (h i)[m]! h else .move (.pos p) (k (h i)[m]! h)
      | none => .no
      else .no
    | _, _ => .no
  | .call p g _ as, h, k => match T g with
    | some f => .look (.name fr g (.func f.ref)) (.move (.name fr g) (.look (.noArgs (.func f.ref) (as.codes.length + 4)) (.move (.args (.func f.ref) (as.codes.length + 4))
        (as.allAsks h fun vs h => ready p (f.asks d vs h k)))))
    | none => .no
  | .list as, h, k => as.allAsks h fun vs h => if vs.length ≤ 0x20000 then .move .tick (.made (vs.map (·.value C.ρ)).toArray fun r => .look (.new r (C.ρ h.n) (C.lists h)) (k (.list h.n) (h.new vs))) else .no
  | .nil, _, _ | .cons .., _, _ => .no
/-- Of the arguments, from the first to the last. -/
def Tm.allAsks : Tm → Lists → (List Item → Lists → Acts) → Acts
  | .nil, h, k => k [] h
  | .cons a r, h, k => a.asks h fun x h => r.allAsks h fun vs h => k (x :: vs) h
  | _, _, _ => .no
end
end
/-- The steps of writing `x`, the value of `a`, in the variable of number `i`. The evaluator looks at the flag after a value, but for `+`, `-` and `*` on two integers, which it does itself. -/
def Tm.puts (C : Ctx) (fr : Frame) (i : Nat) (a : Tm) (x : Item) (h : Lists) (k : Acts) : Acts := match a, x with
  | .arith .., .int n => .look (.freeInt fr i n (C.lists h)) (.move (.putInt fr i n) k)
  | .arith .., _ => .no
  | .div .., x => .look (.free fr i (C.lists h)) (.move (.put fr i (x.value C.ρ)) k)
  | _, x => quiet (.look (.free fr i (C.lists h)) (.move (.put fr i (x.value C.ρ)) k))
/-- Those of the statements of a block, from the one of number `i`; and then `k` of the value, if the block returned. -/
def Body.asks (C : Ctx) (T : Nm → Option Entry) (fr : Frame) (d : Nat) : Array Nat → Body → Nat → Env → Lists → (Option Item → Env → Lists → Acts) → Acts
  | _, .done, _, env, h, k => k none env h
  | lines, .ret a, i, env, h, k => quiet (.move (.pos lines[i]!) (a.asks C T fr d env h fun x h => quiet (k (some x) env h)))
  | lines, .push _ q xs app a rest, i, env, h, k => quiet (.move (.pos lines[i]!) (xs.asks C T fr d env h fun x h => .move (.pos q) (quiet (.look .closed (a.asks C T fr d env h fun v h => match x with
    | .list j => if j < h.n ∧ (h j).size < 0x20000 ∧ app.h = appendH then .push (C.ρ j) (v.value C.ρ) (.move .none (.look .down (.move .down (rest.asks C T fr d lines (i + 1) env (h.push j v) k)))) else .no
    | _ => .no)))))
  | lines, .put j a rest, i, env, h, k => quiet (.move (.pos lines[i]!) (a.asks C T fr d env h fun x h => a.puts C fr j x h (rest.asks C T fr d lines (i + 1) (env.put j x) h k)))
  | lines, .cond _ op a b yes ys _ no ns _ rest, i, env, h, k => quiet (.move (.pos lines[i]!) (quiet (a.asks C T fr d env h fun x h => b.asks C T fr d env h fun y h => match x, y with
    | .int m, .int n =>
      let next : Option Item → Env → Lists → Acts := fun
        | some v, e, h => k (some v) e h
        | none, e, h => rest.asks C T fr d lines (i + 1) e h k
      if ordered op then if intTest op m n then yes.asks C T fr d ys 0 env h next else no.asks C T fr d ns 0 env h next else .no
    | _, _ => .no)))
/-- Those of a call of `f`, whose cell is `r`, from the question whether the call is a usual one to the end of its frame. -/
def Fun.asks (C : Ctx) (T : Nm → Option Entry) (f : Fun) (r : U) (d : Nat) : Steps := fun vs h k =>
  let args := (vs.map (·.value C.ρ)).toArray
  .look (.usual r args) (.opened r args fun fr => .look (.fresh fr (C.lists h)) (.look (.code fr f) (.look (.depth d) (.look (.room d) (.move (.depth (d + 1)) (.move (.enter fr) (.look .untraced
    (f.body.asks C T fr (d + 1) f.lines 0 (.of vs) h fun x _ h => match x with
    | some x => quiet (.move (.depth d) (.look (.plain fr) (.move (.pos fr.callPos) (.move (.leave fr) (.look (.clean fr) (.look (.fresh fr (C.lists h)) (.move (.drop fr) (k x h))))))))
    | none => .no))))))))
/-- The functions of a module, the last one first: each may call those after it in this list, which were written before it. -/
def table (C : Ctx) : List (Fun × U) → Nm → Option Entry
  | [], _ => none
  | (f, r) :: l, n => if n.s = f.name then some ⟨r, f.asks C (table C l) r, f.run fun n => (table C l n).map Entry.means⟩ else table C l n

-- ------------------------------------------------------------
-- What it says of a machine
-- ------------------------------------------------------------

/-- The primitives of a call, and those that write a variable. -/
structure Machine (W : Type) extends CallPrims W where
  put : U → Nat → Value → W → W
  /-- The integer is written in place, and the answer says if it was. -/
  tryInt : U → Nat → Int → Step W Bool
  /-- The variable of this number stands in this cell: another function shares it. -/
  shared : U → Nat → U → W → Prop
  tick : W → W
  made : Array Value → Step W U
/-- Those of the interpreter that runs. -/
noncomputable def real : Machine World where
  toCallPrims := realPrims
  put c i v := after (slotSet c i v)
  tryInt c i n := act (slotIntPrim c i n)
  shared c i d w := (content (Array Value) c w)[i]? = some (.cell d)
  tick := after (Gc.tick 0)
  made a := act (listNew a)
section
variable {W : Type} (p : Machine W)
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
  | .name fr n v => (Any.found p.toCallPrims fr.globals fr.builtins n w).1 = v
  | .counts q => ∃ g, (p.rdFn q w).1.one = some (lenOne g)
  | .noArgs f n => (p.args f n w).1 = #[]
  | .usual f args => (p.usual f args w).1 = true
  | .code fr f => fr.code.body = f.code
  | .fresh fr lists => fr.locals.ref ∉ lists
  | .plain fr => (p.frameObj fr w).1 = false
  | .clean fr => (p.dropped fr w).1 = .clean
  | .new r c lists => r = c ∧ c ∉ lists ∧ c ≠ LeanPython.VM.depth.ref ∧ c ≠ curFrame.ref ∧ c ≠ curPos.ref
  | .free fr i lists => fr.locals.ref ∉ lists ∧ ∀ d ∈ lists, ¬ p.shared fr.locals.ref i d w
  | .freeInt fr i n lists => fr.locals.ref ∉ lists ∧ ((p.tryInt fr.locals.ref i n w).1 = false → ∀ d ∈ lists, ¬ p.shared fr.locals.ref i d (p.tryInt fr.locals.ref i n w).2)
/-- The world after. -/
noncomputable def Move.after (w : W) : Move → W
  | .depth d => p.deepen d w
  | .enter fr => p.enter fr w
  | .pos n => p.setPos n w
  | .quiet => (p.attending w).2
  | .down => (p.hailed w).2
  | .stack => (p.stackLow w).2
  | .name fr n => (Any.found p.toCallPrims fr.globals fr.builtins n w).2
  | .args f n => (p.args f n w).2
  | .none => p.endNone w
  | .leave fr => p.leave fr w
  | .drop fr => (p.dropped fr w).2
  | .tick => p.tick w
  | .put fr i v => p.put fr.locals.ref i v w
  | .putInt fr i n => if (p.tryInt fr.locals.ref i n w).1 then (p.tryInt fr.locals.ref i n w).2 else p.put fr.locals.ref i (.int n) (p.tryInt fr.locals.ref i n w).2
/-- **Every answer that is read from `w` on is the one of the list**, each in the world that the steps before it lead to. -/
def Along : Acts → W → Prop
  | .done, _ => True
  | .no, _ => False
  | .look l k, w => l.true_ p w ∧ Along k w
  | .move m k, w => Along k (m.after p w)
  | .push r v k, w => ∀ t, p.push r v w t → Along k t
  | .opened f args k, w => Along (k (p.opened f args w).1) (p.opened f args w).2
  | .made a k, w => Along (k (p.made a w).1) (p.made a w).2
/-- The lists hold these items, and nothing is owed on them; and there is a cell on which nothing is owed, which says something only where there is no list. -/
def Told (C : Ctx) (h : Lists) (w : W) : Prop := (∃ c, p.due c w = false) ∧ ∀ i < h.n, p.due (C.ρ i) w = false ∧ p.content (C.ρ i) w = (h i).map (·.value C.ρ)
end
/-- The lists are so many cells, and none of them is one of the three where the interpreter writes at each call. -/
structure Ctx.Own (C : Ctx) (h : Lists) : Prop where
  once : ∀ i < h.n, ∀ j < h.n, C.ρ i = C.ρ j → i = j
  none_ : ∀ i < h.n, C.ρ i ≠ depth.ref ∧ C.ρ i ≠ curFrame.ref ∧ C.ρ i ≠ curPos.ref

/-- **For every module of this kind, every function of it and every call that has a meaning**, with as many arguments as parameters and no call but of functions written before: if the answers that the call reads are those that `Entry.asks` lists, `callFunc` gives what the function means, and the lists hold what it says, the new ones too.
Supposed besides: `WorldMemory`, and that the lists are as told where the call begins. **No step says what a list holds after the start**, and the list of the steps is made from the meaning of what came before, never read from the world. An argument of a call inside may be a length or an item that the meaning computed: what is supposed there is that the new frame holds the arguments that it was given. That the evaluator computed these very ones is for the proof. -/
def CallStatement : Prop :=
  WorldMemory → ∀ {C : Ctx} {fs : List (Fun × U)} {n : Nm} {f : Entry} {d : Nat} {vs : List Item} {h : Lists} {w : World}, C.Own h → table C fs n = some f → Told real C h w →
  Along real (f.asks d vs h fun _ _ => .done) w →
  ∃ x h' t, f.means vs h = some (x, h') ∧ view (callFunc f.ref (vs.map (·.value C.ρ)).toArray #[]) w = .ok (x.value C.ρ) t ∧ C.Own h' ∧ Told real C h' t
end Asked
end LeanPython.VM.Kernel
