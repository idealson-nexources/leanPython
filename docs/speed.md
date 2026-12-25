# Handover: speed, replacements of packages, leanSpec (24 December 2026, freeze `acc1534`)

Figures by kind of program are in README, "Performance"; they are replaced by the final measure, not run yet when this was written. The branch `wt/vitesse-gen` has landed since that freeze, with later commits: see the last table.

## How speed is measured
- **Two units.** Time is what the user feels, but moved by 10 to 20 % and more on a shared machine. Instructions (`valgrind --tool=callgrind --callgrind-out-file=/dev/null`, line `Collected`) hardly depend on the load: they serve to compare two builds. They do not see memory: time was about 3.2 times CPython's where instructions were 2.85, and is about 3 where they are 2.32.
- **Reference**: CPython 3.12.13 built with PGO, LTO and BOLT. A plain build of CPython flatters us.
- **64 programs** of the standard library and small loops, geometric mean of the ratios. Each runs in a child made by `fork`, after one run of the same program and a `gc.collect()`; the instructions of a child that does nothing are taken away. History: 3.34 on `4af8d7a`, 2.94 on `0473b62`, 2.88 on `334b1d7`, 2.85 on `f033321`, 2.32 on `5c54401`.
- **For one operation**: run it 2 and 7 times in two processes and divide the difference by the items: start and imports cancel out.
- The tools are in `tests/speed` (its README says how to run them): `speed.py` (all steps of the final measure, resumable; waits for a load under 0.7; writes README's section between the marks `<!-- speed.py … -->`), `programs.py` (the 64 programs), `count.py` (their instructions), `compare.py` (two builds), and tools that find what is slow or large.

Traps, each met at least once:
- The first run of a new binary compiles the library into `~/.cache/leanpython`: it once gave 72,592 instructions an item instead of 2,288. Throw the first run away, or fill the cache first.
- A garbage collection that falls inside a measure can weigh more than the program. Counts of objects decide when it comes, no clock: a change elsewhere can move it into or out of the measure. Collect just before, and look for `Gc.` in the profile before you believe a difference.
- `PYTHONHASHSEED=0`, and none of `LEANPYTHON_*`, `PYTHON*`, `MIMALLOC*` from the shell. Process numbers may be used twice while a machine is busy: check that each has one record.
- The start of the interpreter is noise for a short program: always take a difference, never a whole process.
- A gain in one program says little: run the 64 before landing. A fast path that is no longer taken gives right results and no error: only a count of the ways taken shows it (leanSpec below).

## Where time goes
- Allocating and freeing: a call made 5 objects and a value of a generator up to 12 (count of 23 December). In the profile of `decimal` below, `mi_free`, `lean_dec_ref_cold` and allocation are at the top.
- `decimal`: digits are GMP numbers, each result an instance. Names of attributes and operators are found through a table shared by all classes (`mroStr`), and by a search along the MRO when they are not in it.
- Installation (`venv`, `pip install --no-binary`): no single cause; imports, regular expressions, collections during imports.
- Calls between Python and C, and instances of classes based on a class in C: the largest ratios (README).

## What must not be broken
- `VM/Value.lean`: `Cell` is a mutable reference written in place by C. **Anything that C or Lean replaces at run time must be `opaque`**, never a `def` with `implemented_by`/`extern` whose body says something else: the kernel would prove what is not executed. One such `def` remains: `log10Digits` in `VM/Dec.lean`, whose two bodies are meant to give the same number.
- C that writes into a Lean object must tell the collector: top of `VM/Gc.lean`, a `-- writes:` comment, `tests/writes.py`. Check with `LEANPYTHON_GCCHECK=1 ./test_conformance.sh`. `tests/reads.py` and `tests/cells.py` guard the reads and the global cells.
- Ownership in inline C: an argument without `@&` is owned by the callee. `lean_string_to_utf8` takes its text, `lean_byte_array_copy_slice` borrows its source; `@[export]` functions cannot have borrowed parameters. A mistake shows far away, as a crash in `mi_malloc`.
- In-place updates only when `lean_is_exclusive`: one more reference kept in a local variable makes each update a copy (quadratic time), without a wrong result.
- Fast paths, all of which must fall back to the general code: `VM/Eval.lean` (`execFrom`, `callFuncB`, `callFuncS`, `setLoc`, `forLoop`), `VM/Value.lean` (`ownStr`, `methStr`, slots, hashes of texts), `VM/Code.lean` (`iterStep`; its `example`s check constructor numbers used by the C), `VM/Ops.lean` (`sortQuick`, `again`), `VM/Fast.lean` (bytes and texts), `VM/NdArray.lean` (`element?`).
- `VM/Obj.lean`, `pace`: when collections come. Flags cached in classes are refreshed when an attribute of a class changes (same file). `VM/Tree.lean`: compiled code on disk, its version is a hash of the files that decide its meaning.

- `VM/Value.lean`, the table of the attributes of classes: a line holds the cell of the dict that has the name. **Whoever adds a name to the dict of a class, takes one away, or gives a class other bases calls `clsGrew`**, C code included; otherwise an old answer is given. `tests/conformance/class_lookups` tries these changes between two lookups.
- `VM/Code.lean`, `iterStep`; `VM/Lib/Pickle.lean`, `usual` and `plain`; `VM/Lib/Struct.lean`: they answer for the exact built-in types only and leave all else to the general code before anything is changed.
- `VM/Eval.lean`, `lightEnd`: takes the frame, does not borrow it. The variables of a generator that ends are released from the first to the last only if nothing else holds the frame (`tests/conformance/finalizer_order`).

## What remains
`next-speed.md`: each subject with its cost today, the idea, the files, the risk, what was tried, and how to measure.

## What landed after `acc1534`
Instructions of the 64 programs, against `f3d8c52`: geometric mean 0.8430.

| Content | Programs, times their instructions before |
| --- | --- |
| `Lib/SreMatch.lean`: matcher on nodes | 0.03 `re.findall`, 0.08 `re.sub`, 0.57 `textwrap`, 0.92 `tokenize`; 1.12 `re.compile` |
| `pickle`, usual objects in a row | 0.36 `loads`, 0.52 `dumps` |
| `struct` in place | 0.62 |
| Iterators in one step of C | 0.67 `chain`, 0.76 dicts, 0.77 `product` |
| `decimal`, GMP's memory from mimalloc | 0.73 |
| Attributes, `super`, abstract classes, instances | 0.91 `class`, 0.95 `enum`, 0.93 `inspect`; more in programs with deep classes (Odoo) |

Losses: `re.compile` 1.12 (`next-speed.md`), the others 1.02 at most.

Checked on 24 December, on the last builds before it landed: 77 files of CPython, then 31 of them again (3,283 tests), all failures in `tests/cpython/known.txt` or beyond their time on a loaded machine (replayed alone; `math` test_sumprod_stress and `json` with 100,000 nested lists stay beyond 400 s, as before); the conformance programs and 22 files of CPython on a build that aborts when a counted reference is used after its end (`tests/freed.py`; the few changes made after that build count no references in C).

A fault of this lot, found late and worth knowing: GMP's digits now come from mimalloc, whose heap the collector walks. They must begin with a word 0, or a number of two words is taken for a cell when its lowest word looks like the header of one (one random number in 256). `LEANPYTHON_GCCHECK=1` now looks at the header of every block of that heap: anything else that is placed there must begin with a word 0 too.

## Replacements of packages (`PythonLib/src`) and leanSpec
- Rules: hidden unless `LEANPYTHON_REPLACEMENTS=1`; limited to what leanSpec needs; what is not supported raises, never an invented value; `tests/replacements.sh` compares them with recorded outputs of the real packages (`-v`: what they refuse). A new feature needs its lines there.
- Known faults: the replacement of `pytest` passes over options that it does not know and takes the value of `-p` or `-o` for a path ("no tests ran", code 5); it should refuse them. The refusals of `pydantic` are shown by `-v`.
- leanSpec: command in `CLAUDE.md`, last full result in README. The heavy tests depend on `NdArray.element?`: when instances got numbered slots (`f325447`), it silently took the general code, and `xmss/test_interface.py` went from 90 to 632 s. `LeanPythonTest/Stdlib.lean` counts since then how often the general code runs. Its times with the replacements and with the real packages, with and without numba, come from the final measure.
