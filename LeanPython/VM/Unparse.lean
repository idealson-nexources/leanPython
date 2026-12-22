/- Source text of expressions, for postponed annotations: a port of CPython's `ast_unparse.c`. -/
import LeanPython.VM.Syntax
import LeanPython.VM.NumFmt
set_option autoImplicit false

namespace LeanPython.VM.Syn.Unparse

def par (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

partial def constText : Constant → String
  | .none_ => "None" | .true_ => "True" | .false_ => "False" | .ellipsis => "..."
  | .int n => toString n
  | .float_ f => if f.isInf then (if f > 0 then "1e309" else "-1e309") else floatRepr f
  | .imaginary f => if f.isInf then "1e309j" else complexRepr 0 f
  | .complex a b => complexRepr a b
  | .tuple cs => "(" ++ ", ".intercalate (cs.map constText) ++ (if cs.length == 1 then ",)" else ")")
  | .frozenset cs => if cs.isEmpty then "frozenset()" else "frozenset({" ++ ", ".intercalate (cs.map constText) ++ "})"
  | .string s u => (if u then "u" else "") ++ strRepr s
  | .bytes b => bytesRepr b

def binText : BinOp → String × Nat
  | .add => (" + ", 10) | .sub => (" - ", 10) | .mult => (" * ", 11) | .matMult => (" @ ", 11) | .div => (" / ", 11) | .mod => (" % ", 11)
  | .floorDiv => (" // ", 11) | .lShift => (" << ", 9) | .rShift => (" >> ", 9) | .bitOr => (" | ", 6) | .bitXor => (" ^ ", 7)
  | .bitAnd => (" & ", 8) | .pow => (" ** ", 13)
def cmpText : CmpOp → String
  | .eq => " == " | .notEq => " != " | .lt => " < " | .ltE => " <= " | .gt => " > " | .gtE => " >= " | .is_ => " is " | .isNot => " is not "
  | .in_ => " in " | .notIn => " not in "

mutual
/-- `lv` is the priority of the context: 0 tuple, 1 test, 2 or, 3 and, 4 not, 5 comparison, 6–11 binary, 12 factor, 13 power, 14 await, 15 atom. -/
partial def expr (e : Expr) (lv : Nat := 1) : String :=
  let seq (es : List Expr) := ", ".intercalate (es.map (expr · 1))
  match e with
  | .boolOp op es _ =>
    let (t, pr) := match op with | .and_ => (" and ", 3) | .or_ => (" or ", 2)
    par (lv > pr) (t.intercalate (es.map (expr · (pr + 1))))
  | .binOp a op b _ =>
    let (t, pr) := binText op
    let r := pr == 13
    par (lv > pr) (expr a (if r then pr + 1 else pr) ++ t ++ expr b (if r then pr else pr + 1))
  | .unaryOp op a _ =>
    let (t, pr) := match op with | .invert => ("~", 12) | .not_ => ("not ", 4) | .uAdd => ("+", 12) | .uSub => ("-", 12)
    par (lv > pr) (t ++ expr a pr)
  | .lambda_ a b _ => par (lv > 1) ((if a.args.isEmpty && a.posOnlyArgs.isEmpty then "lambda" else "lambda ") ++ args a ++ ": " ++ expr b 1)
  | .ifExp c a b _ => par (lv > 1) (expr a 2 ++ " if " ++ expr c 2 ++ " else " ++ expr b 1)
  | .dict ps _ => "{" ++ ", ".intercalate (ps.map fun (k, v) => match k with
      | some k => expr k 1 ++ ": " ++ expr v 1
      | none => "**" ++ expr v 6) ++ "}"
  | .set_ es _ => "{" ++ seq es ++ "}"
  | .generatorExp x gs _ => "(" ++ expr x 1 ++ comps gs ++ ")"
  | .listComp x gs _ => "[" ++ expr x 1 ++ comps gs ++ "]"
  | .setComp x gs _ => "{" ++ expr x 1 ++ comps gs ++ "}"
  | .dictComp k v gs _ => "{" ++ expr k 1 ++ ": " ++ expr v 1 ++ comps gs ++ "}"
  | .yield_ none _ => "(yield)"
  | .yield_ (some x) _ => "(yield " ++ expr x 1 ++ ")"
  | .yieldFrom x _ => "(yield from " ++ expr x 1 ++ ")"
  | .await_ x _ => par (lv > 14) ("await " ++ expr x 15)
  | .compare a r _ => par (lv > 5) (r.foldl (fun s (op, b) => s ++ cmpText op ++ expr b 6) (expr a 6))
  | .call f [g@(.generatorExp ..)] [] _ => expr f 15 ++ expr g 1
  | .call f as_ ks _ => expr f 15 ++ "(" ++ ", ".intercalate (as_.map (expr · 1) ++ ks.map fun k => match k.name with
      | some n => n ++ "=" ++ expr k.value 1
      | none => "**" ++ expr k.value 1) ++ ")"
  | .constant c _ => constText c
  | .fstring ps _ => "f" ++ strRepr (String.join (ps.map (piece ·)))
  | .formattedValue .. => piece e
  | .attribute o n _ => expr o 15 ++ (match o with | .constant (.int _) _ => " ." | _ => ".") ++ n
  | .subscript o i _ => expr o 15 ++ "[" ++ expr i 0 ++ "]"
  | .starred x _ => "*" ++ expr x 6
  | .slice a b c _ => let f (x : Option Expr) := (x.map (expr · 1)).getD ""
    f a ++ ":" ++ f b ++ (match c with | some c => ":" ++ expr c 1 | none => "")
  | .name n _ => n
  | .list_ es _ => "[" ++ seq es ++ "]"
  | .tuple [] _ => "()"
  | .tuple es _ => par (lv > 0) (seq es ++ if es.length == 1 then "," else "")
  | .namedExpr t v _ => par (lv > 0) (expr t 15 ++ " := " ++ expr v 15)
partial def piece (e : Expr) : String :=
  match e with
  | .constant (.string s _) _ => (s.replace "{" "{{").replace "}" "}}"
  | .fstring ps _ => String.join (ps.map piece)
  | .formattedValue x c s _ =>
    let t := expr x 2
    (if t.startsWith "{" then "{ " else "{") ++ t ++ (match c with | some c => s!"!{c}" | none => "")
      ++ (match s with | some s => ":" ++ piece s | none => "") ++ "}"
  | e => expr e
partial def comps (gs : List Comprehension) : String :=
  String.join (gs.map fun g => (if g.isAsync then " async for " else " for ") ++ expr g.target 0 ++ " in " ++ expr g.iter 2
    ++ String.join (g.ifs.map fun i => " if " ++ expr i 2))
partial def args (a : Arguments) : String :=
  let one (x : Arg) (d : Option Expr) := x.name ++ (match x.annotation with | some n => ": " ++ expr n 1 | none => "")
    ++ (match d with | some d => "=" ++ expr d 1 | none => "")
  let pos := a.posOnlyArgs ++ a.args
  let ds := List.replicate (pos.length - a.defaults.length) none ++ a.defaults.map some
  let ps := (pos.zip ds).map fun (x, d) => one x d
  let npo := a.posOnlyArgs.length
  let ps := if npo > 0 then ps.take npo ++ ["/"] ++ ps.drop npo else ps
  let star := match a.varArg with
    | some v => ["*" ++ one v none]
    | none => if a.kwOnlyArgs.isEmpty then [] else ["*"]
  let kw := (a.kwOnlyArgs.zip (a.kwDefaults ++ List.replicate a.kwOnlyArgs.length none)).map fun (x, d) => one x d
  ", ".intercalate (ps ++ star ++ kw ++ (match a.kwArg with | some k => ["**" ++ one k none] | none => []))
end

end LeanPython.VM.Syn.Unparse
