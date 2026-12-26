/- C API: the tables of the frozen modules, `_PyImport_FrozenBootstrap`, `_PyImport_FrozenStdlib` and `_PyImport_FrozenTest` (`Python/frozen.c`). -/
import LeanPython.VM.Capi.Core
import LeanPython.VM.Lib.Marshal
set_option autoImplicit false

namespace LeanPython.VM.Capi
/-- New reference to the code of the module with this number in `frozen`. -/
def frozenCode (i : Nat) : BaseIO USize := obj do
  let some x := frozen[i]? | badCall
  frozenCodeOf x

open Lean in
/-- The tables, and for each module the function that gives its code. They have no marshalled bytes and a size of 0, as CPython allows for what is only "deepfrozen":
the code is made from the text in the binary when it is asked for. -/
macro "frozenTables" : command => do
  let word := ".quad "
  let table (u : String) (mods : List (Nat × String)) (label : String) : String :=
    s!"{label}:\\n" ++ String.join (mods.map fun (i, n) =>
      s!"{word}Lfz_n{i}, 0\\n.long 0, {if frozenPkg n then 1 else 0}\\n{word}{u}PyLean_frozen_{i}\\n") ++ s!"{word}0, 0, 0, 0\\n"
  let mods := (List.range frozen.length).zip (frozen.map (·.1))
  let body (u : String) : String :=
    ".p2align 3\\n" ++ table u (mods.take 3) "Lfz_boot" ++ table u ((mods.drop 3).take (mods.length - 14)) "Lfz_lib" ++ table u (mods.drop (mods.length - 11)) "Lfz_test" ++
    String.join ([("Bootstrap", "boot"), ("Stdlib", "lib"), ("Test", "test")].map fun (n, l) =>
      s!".globl {u}_PyImport_Frozen{n}\\n" ++ (if u.isEmpty then s!".type _PyImport_Frozen{n}, @object\\n.size _PyImport_Frozen{n}, 8\\n" else "") ++
      s!"{u}_PyImport_Frozen{n}: {word}Lfz_{l}\\n") ++
    String.join (mods.map fun (i, n) => s!"Lfz_n{i}: .asciz \\\"{n}\\\"\\n")
  let code := Syntax.mkStrLit ("({\n%:ifdef __APPLE__\n__asm__(\".ifndef __PyImport_FrozenBootstrap\\n.pushsection __DATA,__data\\n" ++ body "_" ++
    ".popsection\\n.endif\\n\");\n%:else\n__asm__(\".ifndef _PyImport_FrozenBootstrap\\n.pushsection .data.rel,\\\"aw\\\",@progbits\\n" ++ body "" ++
    ".popsection\\n.endif\\n\");\n%:endif\nlean_box(0); })")
  let c := mkIdent `c
  let export_ := mkIdent `export
  let gets ← mods.toArray.mapM fun (i, _) =>
    `(@[$export_:ident $(mkIdent (Name.mkSimple s!"PyLean_frozen_{i}")):ident] def $(mkIdent (Name.mkSimple s!"frozenGet{i}")) : BaseIO USize := frozenCode $(quote i))
  let data ← `(@[extern $c:ident inline $code:str] private opaque frozenDataPrim (u : Unit) : BaseIO Unit
    @[noinline] private def frozenData : BaseIO Unit := frozenDataPrim ()
    initialize frozenData)
  return ⟨mkNullNode (gets.map (·.raw) ++ #[data.raw])⟩

frozenTables

end LeanPython.VM.Capi
