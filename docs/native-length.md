# The length of an exact list, from the C that Lean writes

`len(xs)`, for `xs` an exact list, is `lenOne fn (.list r)` in the evaluator (`VM/Builtins.lean`). `len_list` (`VM/Kernel.lean`) is a theorem about it: `lenOne` reads the cell of the list once and gives the size of what was read. `rdList`, the read, is `opaque`: C does it. A proof about a program that calls `len` therefore asked a law, `Any.Core.holds`: *the array that is read in the cell of a told list is the very list that is told*.

This page is about the C behind it, and about a client that does not ask that law any more. **Neither the allocator nor a compiler is covered**, and:

**What the client gains in the logic is only this: `holds` is asked of the sizes, no longer of the items.** `Model.native_iff` proves it: for any machine,

    (∃ out Big at_, Native out Big at_ A)  ↔  for every told list of fewer than 2^63 items, as many items are read as are told.

`Native` speaks of a memory by a parameter, `at_`, and nothing in Lean ties it to the memory of the program that runs: one that is made from the size that is read will do, and `emitted` is then a theorem (`emitted_made`). What `at_` is meant to be is said in words. What is proved about C, whatever the memory, is `len_right`, and it stands by itself. See "Can the memory be tied down?".

## What was done

| File | What it holds |
|---|---|
| `tools/native_len.py` | takes `lenOne` out of `.lake/build/ir/LeanPython/VM/Builtins.c`, for a list, with the functions of `lean.h` that it calls; clang's syntax tree of them becomes `KernelLenCode.lean`. `--check`: is it still so? `--slice`: the text in C |
| `VM/KernelC.lean` | a small language of C and its evaluator |
| `VM/KernelLenCode.lean` | the 28 functions, as data; written by the tool |
| `VM/KernelLen.lean` | `Shape`, `Outside`, and `len_right` |
| `VM/KernelLenCall.lean` | `Any.Unread`, `Any.Native`, `read_len`, `count_call`; the machine where all is true at once |
| `LeanPythonTest/NativeLen.lean` | the evaluator on the grid of counts and sizes; the negative controls |
| `tests/native/len.py` | the same C compiled, on the same grid |
| `tests/native/refused.py` | what the tool refuses and what it takes |
| `tests/conformance/list_length.py` | `len` seen from Python, against CPython 3.12.16 |

The code: function `lp_LeanPython_LeanPython_VM_lenOne`, its `case 12` (the tag of `Value.list`), in `Builtins.c` with SHA-256 `e531d2ce…`, written by Lean 4.37.1 (`lean.h`: `f996ee1e…`), Linux x86-64. The tool keeps that case; for another tag the evaluator gives no result.

## The semantics

- A pointer is an object and an offset. The memory gives, for the two, a word **or nothing**; a read or a write where there is nothing stops the run. So a run that ends has used nothing that was given back.
- Integers have the width that clang writes, and its conversions.
- **A signed integer that overflows gives no result** (`fit`); an unsigned one wraps around, and so does the atomic operation, as C says. So `len_right` also says that this C has no such overflow, for any counts. `>>` of a signed integer keeps the sign: C leaves it to the compiler, and clang does so.
- Operands and arguments are run from left to right, where C fixes no order. The tool refuses C in which one of them writes what another reads or writes, so that the order cannot be seen.
- A `goto` goes forward, to a label of the statements around it; any other has no result.
- Four functions are compiled elsewhere and could be reached: `lean_dec_ref_cold`, `lean_big_size_t_to_int`, `lean_alloc_ctor`, `lp_lent_in`. They are parameters. `Outside` is the contract of the first three. The last has none: the mark of a list that C code holds is not set (`Shape.open_`), and the proof shows that it is not called. What else the text names (`lean_inc_ref_huge_n`, `lean_free_object`, `__builtin_unreachable`) is not reached either.

The tool takes what is on its lists and nothing else: kinds of nodes with the keys that clang may give them, types, storage of variables (none: `static`, `register`, `extern`, thread, attributes are refused), casts, operators with their types, fields with their types, items of 8 bytes by an `unsigned int`, one atomic operation (`fetch_sub`, relaxed, on an `int`), two builtins, and the lines for the preprocessor before the function. For the rest it stops with the file, the line and the reason. `tests/native/refused.py` tries 119 pieces of C that it must refuse, and compares 83 functions that it takes, run by the evaluator, with the same compiled: 4136 calls. Until 31 December the first version took some of these without a word and wrongly (a `static` variable as a local one, `fetch_add` and `exchange` as `fetch_sub`, items of 4 bytes as items of 8; the evaluator shifted `-1 >> 1` without its sign). None of it was in the C of `len`: `KernelLenCode.lean` is the same, character for character.

`len_right`: with `Shape` and `Outside`, for any counts of the function, the value, the cell and the array (one holder, several, several threads, permanent) and any size `n` under 2^63, the call ends with a `Value.int` that stands for `n`.

## The change of dependencies

The client here is `count_call`: `def count(xs): return len(xs)`, from its call.

| | Before (`Ground`) | After (`Unread`, `Native`) |
|---|---|---|
| `Any.Core.holds` | asked | **not asked, and not implied**: `Model.holds_not` |
| `Any.Core.holds_keeps` | asked | asked, as `Any.Unread.keeps`: a read leaves what is told |
| the other laws of `Ground` | asked | asked, of a machine that has *some* reading of lists, of which nothing is said of what this one reads |
| `Any.Native.emitted` | believed, and not written | **asked, and written**: what the C gives in the memory `at_`, `lenOne` gives (`emitted_iff`) |
| `Any.Native.shape` | not written | **asked**: the memory of a told list holds a list of as many items (`Shape`, `Outside`). Nothing about the items |
| size | - | under 2^63 |

**Is it one less?** No: it is the same one, narrowed.

- *In the logic*, `Native` is `holds` for the sizes (`native_iff`). The items and their order are no longer asked: `Model.unread_ground` is a machine, with a world to begin with, where every new hypothesis is true and each list is read **backwards**, so that `holds` is false (`Model.holds_not`).
- *In words*, if `at_` is the memory of the program that runs, `Native` says why the sizes agree: a compiler keeps a meaning, a memory is well formed. `shape_of_holds`: `holds`, `emitted`, and "the memory is that of a list, of any size" give `Native`.
- *One thing is asked that `holds` did not ask*: `Shape.open_`, that no C code of an extension holds the list (the mark on its cell). `holds` spoke of a lent list too. In `shape_of_holds` it is a part of `valid`. For a list that is lent, `shape` is false of the real memory, and `len` goes through `lp_lent_in`, of which nothing is said here.

### Can the memory be tied down?

Not with what this repository allows, and we did not find a way that would be honest.

- A theorem whose conclusion speaks of Lean's values only, and which asks `P at_` for a free `at_`, is the theorem that asks `∃ at_, P at_`: it is so for every `P`, however much it says of the memory. To fix `at_` once for all clients, or to ask more of the memory (the items, the other cells), changes `P` and not this. Whether a made memory does for another `P` has to be looked at for each; for `Native` it does.
- To tie it down `at_` must be a constant. Lean has no function from a world to the bytes of the process. An `opaque` one would be a name with nothing behind it: no theorem could tell it from another, no test could look at it, and every proof would hold for any memory as before. It would look like an anchor and be none, so it is not there.
- What does not depend on it: `len_right`, about the C and any memory.

## Proved, tested, supposed

| | |
|---|---|
| **Proved**, with `propext`, `Classical.choice`, `Quot.sound` | `len_right`; `read_len`, `count_call`; `native_iff`; `shape_of_holds`; `outside_runtime` (the contracts are true of a runtime written in Lean); `unread_ground`, `holds_not` |
| **Tested** | the C compiled by `leanc -O1` and `-O3` gives what the evaluator gives: 681 calls with ends and large numbers written for the test, 645 of them with Lean's own runtime; `len` in leanPython and in CPython 3.12.16, the same lines; the text of `KernelLenCode.lean` is what the tool writes; what the tool refuses and what it takes (`tests/native/refused.py`) |
| **Supposed** | *that `at_` is the memory of the program*: in words only. *Memory*: `Shape` for each told list: that all C which writes a list keeps it is proved nowhere. *Functions compiled elsewhere*: `Outside`; for the real `lean_dec_ref_cold` and `lean_big_size_t_to_int` it was read and tried. *Allocator*: a new block is no block in use (`Outside.room`, `Outside.number`). *Extraction*: `emitted`, Lean's compiler with the C of the cells. *Compiler of C*. *Translation*: clang's tree, the tool and `KernelC.lean` say what C says |

The threads of a program hold the turn when they run this code; the evaluator has one thread and says nothing of a memory that changes under it.

At `-O0` nothing was compared: functions of `lean.h` that no call reaches stay there, and name symbols that the test does not have.

## Negative controls

| | |
|---|---|
| a size out of the conversion | 2^63 gives 0, 2^63 + 5 gives 5 (`out_of_range`): the bound of `len_right` is needed. An array of `n` items takes 24 + 8 n bytes, so none has this size |
| an object that is not a list | another tag, or a cell with no array in it: no result (`no_list`). From Python: tuples, texts, subclasses, objects without a length and wrong answers of `__len__`, as in CPython |
| the C altered | another offset for the size; no count taken on the array; the array given back before the size is read: the conclusion fails (`further_refuted`, `nothing_refuted`, `before_refuted`). The last is not seen when the array has another holder |

## When the program changes

After a change of `lenOne`, of `Value` or of Lean: `python3 tools/native_len.py --check`. If it says no, write the code again (without an option) and see whether `KernelLen.lean` still compiles; then `python3 tests/native/len.py`.
