# Priorities, and what speed may not cost

Set by the owner of the project on 26 December 2026. When two aims disagree, the first one of this table wins.

| | Aim |
|---|---|
| 1 | The meaning of a program is the one of CPython |
| 2 | One can reason formally about the code that runs |
| 3 | Identity, sharing and mutation of objects are preserved |
| 4 | Results are stable and can be had again |
| 5 | The packages of Python work |
| 6 | Speed and memory |

**The objects of Python are represented in Lean, and stay so**, even if that takes more time and memory than CPython. The gap is not taken as irreducible: much can be gained without touching this.

| Optimization | |
|---|---|
| Fewer allocations that serve nothing | yes |
| Reuse of a structure whose uniqueness is established | yes |
| Special forms of frequent operations | yes |
| Caches | yes, with their invariant written beside them: what is kept, when it is true, what ends it |
| Lean objects replaced on a large scale by structures of C that Lean does not see into | no |
| `unsafe` as a habit | no |
| One more `@[implemented_by]` or `@[extern]` in place of a definition, without the reason why both agree | no |

An object of Python as Lean represents it is one thing, its form in memory is another. Proofs are to bear on a stated semantics of identity and mutation, not on addresses.

**No Mathlib**, for proofs either: the project has no dependency (`lake-manifest.json` is empty). What a proof needs comes from the library of Lean itself (`Init`, `Std`), or is written here.

## For each change made for speed

Its commit says: which line of the table above it is; the invariant, if it keeps something; for code of C that stands for a definition, why both agree (`LeanPythonTest/Logic.lean` refuses what does not say it). A gain that needs a "no" is not taken, whatever its size.

## Where the code stands

Counted on 26 December in `VM/`, `Interpreter/` and `PythonLib/`:

- 7,569 `def`, of which 865 `partial`; 522 `@[extern]`, 10 `@[implemented_by]`, 529 `opaque`; no `sorry`, no `axiom`. Most `@[extern]` are calls of the system and of the C API.
- **Aim 2 is far.** The evaluator is made of `partial` functions in `EIO`: the kernel of Lean knows their type and nothing of what they do. Four theorems, three of which say that what is the same object is equal (`eq_of_sameObj`, `eq_of_sameArr`, `eq_of_sameStr`). Since then, the positions, parts, `find`, `startswith` and `endswith` of texts say what they give, above ten beliefs about C (`VM/Ref.lean`; [runtime.md](runtime.md), "Texts: believed and proved").
  No semantics of cells, identity and mutation is written down. What is true today: no theorem that Lean accepts is false of the program because of code put in place of a definition (`Logic.lean`).
- **Aim 3 has a hole**: numbers, texts, ranges and slices have no identity, `is` compares them by value ([next-language.md](next-language.md), 1.10). 15 of the 38 tests of CPython's suite that fail here only come from there. It was
  left so for speed, which is no sufficient reason with this order: to be studied again, by measure.
