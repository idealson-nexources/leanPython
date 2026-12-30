/- `KernelStrip.lean`: `s.strip()`, `lstrip`, `rstrip`; `KernelText.lean`: the truth of a text. The function that the theorems speak of tried against lists of code points, then what a program finds as `str.strip`; altered laws, of which an example shows that they are false. -/
import LeanPython.Interpreter.Core
import LeanPython.VM.KernelStrip
set_option autoImplicit false

namespace TextStripTest
open LeanPython.VM LeanPython.VM.Kernel LeanPython.VM.Strings LeanPython.Interpreter

private def program := "class Odd(str):
    def strip(self):
        return 7
o = Odd(' ab ')
def tidy(s):
    return s.strip()
def left(s):
    return s.lstrip('x')
def full(s):
    if s:
        return 1
    return 0
"
private def withPython (act : U → M String) : BaseIO String := do
  hosted.set true
  hereIsMain
  config.set { argv := #[""] }
  let r ← (do
    start (← libPath)
    runSource program "t.py" none
    let some (.module d) := (← rdDict sysModules).getStr? "__main__" | return "no __main__"
    act d : M String).toBaseIO
  let r ← match r with
    | .ok s => pure s
    | .error e => match ← (formatExc.headline e).toBaseIO with | .ok m => pure m | .error _ => pure "exception"
  discard <| finish.toBaseIO
  return r

/-- Texts as a program can have them, some with a mark; white space of ASCII and of the rest, and characters that are none. -/
private def texts : List Value :=
  let u := spellRaw (Char.ofNat 0x10F000).toString
  let far := (Char.ofNat 0x3000).toString ++ (Char.ofNat 0x85).toString
  ["", " ", " \t\n", "ab", " ab", "ab ", "  a b\r\n", "xabx", "\u200b a", "é ", " é", far, far ++ "é" ++ far, u, " " ++ u ++ " ", u ++ " a", far ++ u ++ far, "x" ++ u ++ "x",
    String.ofList (List.replicate 300 ' ') ++ "ab" ++ String.ofList (List.replicate 300 ' ')].map mkText
private def ends (l r : Bool) (p : Nat → Bool) (s : List Nat) : List Nat :=
  let s := if l then s.dropWhile p else s
  if r then (s.reverse.dropWhile p).reverse else s

private def ordInv (c : Nat) : Char := if 0xD800 ≤ c && c ≤ 0xDFFF then 'x' else Char.ofNat c
/-- info: "228 texts, wrong 0; altered: the text itself 95, only blanks 28" -/
#guard_msgs in #eval withPython fun _ => do
  let mut n := 0; let mut wrong := 0; let mut itself := 0; let mut blanks := 0
  for v in texts do
    let some s := v.text? | throw .none
    for (name, l, r) in [("strip", true, true), ("lstrip", true, false), ("rstrip", false, true)] do
      for x in [Value.unbound, .none, .lit "x ", .lit "é"] do
        n := n + 1
        let p (c : Nat) : Bool := match x.text? with | some t => (points t).contains c | none => isSpace (ordInv c)
        let is := ends l r p (points s).toList
        let args := if x matches .unbound then #[] else #[x]
        let whole ← call (← getattr v name) args
        -- the function of the theorem, twice: also where `StripBy` does not hold (a mark, and characters given)
        let one ← stripFn name l r v #[x]
        let two ← stripFn name l r v #[x]
        for got in [whole, one, two] do
          let some t := got.text? | wrong := wrong + 1
          if (points t).toList != is || got.isWide != hasEsc t then wrong := wrong + 1
        if is != (points s).toList then itself := itself + 1
        if is != ends l r (· == 32) (points s).toList && !x.isText then blanks := blanks + 1
  return s!"{n} texts, wrong {wrong}; altered: the text itself {itself}, only blanks {blanks}"

-- `Facts.TextMethod` but for `fn`, which is a function (`registers` says what is put there), and `Signed`: what a program finds in `str`; then the calls as they are compiled
/-- info: "strip lstrip rstrip: class, found, own; least 0, npos 1, names 1; tidy, left" -/
#guard_msgs in #eval withPython fun m => do
  let .cls c := strT | return "no class"
  for n in (#["strip", "lstrip", "rstrip"] : Array Nm) do
    let .bi _ 1 r ← mroStr c n.h n.s | return "not found"
    unless isCls strT (← rdFn r).owner do return "of another"
  let g := parseSig stripSig
  let body (n : String) : M Block := do match ← getattr (.module m) n with | .func r => return (← rdFunc r).code.body | _ => return .mk #[] #[] false
  let one := if (← body "tidy") matches .mk #[.ret (.meth _ _ (.loc 0 _ _) _ #[])] _ _ then "tidy" else "?"
  let two := if (← body "left") matches .mk #[.ret (.meth _ _ (.loc 0 _ _) _ #[.const (.str _)])] _ _ then "left" else "?"
  return s!"strip lstrip rstrip: class, found, own; least {g.least}, npos {g.npos}, names {g.names.size}; {one}, {two}"

/-- info: "'ab' 'ab x' 7" -/
#guard_msgs in #eval withPython fun m => do
  let run (n : String) (v : Value) : M String := do reprV (← call (← getattr (.module m) n) #[v])
  -- the last one is of a subclass, whose method is code of the program: the theorems do not speak of it
  return s!"{← run "tidy" (.lit " ab ")} {← run "left" (.lit "xxab x")} {← run "tidy" (← getattr (.module m) "o")}"

-- the truth of a text; altered: a text of blanks is false, a text with a mark is false
/-- info: "wrong 0; altered: blanks 3, marks 5" -/
#guard_msgs in #eval withPython fun m => do
  let mut wrong := 0; let mut blanks := 0; let mut marks := 0
  let full ← getattr (.module m) "full"
  for v in texts do
    let some s := v.text? | throw .none
    let is := (points s).size != 0
    let got ← truthy v
    if got != is || got != textTrue v || (← reprV (← call full #[v])) != (if is then "1" else "0") then wrong := wrong + 1
    if got != s.any (!isSpace ·) then blanks := blanks + 1
    if got != (is && !v.isWide) then marks := marks + 1
  return s!"wrong {wrong}; altered: blanks {blanks}, marks {marks}"

/-- info: 'LeanPython.VM.Kernel.truthy_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms truthy_text
/-- info: 'LeanPython.VM.Kernel.cond_loc_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cond_loc_text
/-- info: 'LeanPython.VM.Kernel.strip_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms strip_text
/-- info: 'LeanPython.VM.Kernel.nat_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nat_method
/-- info: 'LeanPython.VM.Kernel.told_text_method' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms told_text_method
/-- info: 'LeanPython.VM.Kernel.does_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_strip
/-- info: 'LeanPython.VM.Kernel.does_strip_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms does_strip_of
/-- info: 'LeanPython.VM.Kernel.Model.text_method_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.text_method_facts
end TextStripTest
