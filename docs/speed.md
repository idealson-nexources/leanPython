# Handover: speed, replacements of packages, leanSpec (24 December 2026, freeze `acc1534`)

Figures by kind of program are in README, "Performance"; they are replaced by the final measure, not run yet when this was written. Commits of the branch `wt/vitesse-gen` are **not merged**.

## How speed is measured
- **Two units.** Time is what the user feels, but moved by 10 to 20 % and more on a shared machine. Instructions (`valgrind --tool=callgrind --callgrind-out-file=/dev/null`, line `Collected`) hardly depend on the load: they serve to compare two builds. They do not see memory: time was about 3.2 times CPython's where instructions were 2.85.
- **Reference**: CPython 3.12.13 built with PGO, LTO and BOLT. A plain build of CPython flatters us.
- **64 programs** of the standard library and small loops, geometric mean of the ratios. Each runs in a child made by `fork`, after one run of the same program and a `gc.collect()`; the instructions of a child that does nothing are taken away. History: 3.34 on `4af8d7a`, 2.94 on `0473b62`, 2.88 on `334b1d7`, 2.85 on `f033321`.
- **For one operation**: run it 2 and 7 times in two processes and divide the difference by the items: start and imports cancel out.
- The tools are in `tests/speed` (its README says how to run them; small runners of ours for iterators and regular expressions are not there): `speed.py` (all steps of the final measure, resumable; waits for a load under 0.7; writes README's section between the marks `<!-- speed.py … -->`), `programs.py` (the 64 programs), `count.py` (their instructions), `compare.py` (two builds).

Traps, each met at least once:
- The first run of a new binary compiles the library into `~/.cache/leanpython`: it once gave 72,592 instructions an item instead of 2,288. Throw the first run away, or fill the cache first.
- A garbage collection that falls inside a measure can weigh more than the program. Counts of objects decide when it comes, no clock: a change elsewhere can move it into or out of the measure. Collect just before, and look for `Gc.` in the profile before you believe a difference.
- `PYTHONHASHSEED=0`, and none of `LEANPYTHON_*`, `PYTHON*`, `MIMALLOC*` from the shell. Process numbers may be used twice while a machine is busy: check that each has one record.
- The start of the interpreter is noise for a short program: always take a difference, never a whole process.
- A gain in one program says little: run the 64 before landing. A fast path that is no longer taken gives right results and no error: only a count of the ways taken shows it (leanSpec below).

## Where time goes
- Allocating and freeing: a call made 5 objects and a value of a generator up to 12 (count of 23 December). In the profile of `decimal` below, `mi_free`, `lean_dec_ref_cold` and allocation are at the top.
- `decimal`: digits are GMP numbers, each result an instance. Regular expressions: general matcher (replaced on `wt/vitesse-gen`). Names of attributes and operators looked up as strings (`mroStr`).
- Installation (`venv`, `pip install --no-binary`): no single cause; imports, regular expressions, collections during imports.
- Calls between Python and C, and instances of classes based on a class in C: the largest ratios (README).

## What must not be broken
- `VM/Value.lean`: `Cell` is a mutable reference written in place by C. **Anything that C or Lean replaces at run time must be `opaque`**, never a `def` with `implemented_by`/`extern` whose body says something else: the kernel would prove what is not executed. One such `def` remains: `log10Digits` in `VM/Dec.lean`, whose two bodies are meant to give the same number.
- C that writes into a Lean object must tell the collector: top of `VM/Gc.lean`, a `-- writes:` comment, `tests/writes.py`. Check with `LEANPYTHON_GCCHECK=1 ./test_conformance.sh`. `tests/reads.py` and `tests/cells.py` guard the reads and the global cells.
- Ownership in inline C: an argument without `@&` is owned by the callee. `lean_string_to_utf8` takes its text, `lean_byte_array_copy_slice` borrows its source; `@[export]` functions cannot have borrowed parameters. A mistake shows far away, as a crash in `mi_malloc`.
- In-place updates only when `lean_is_exclusive`: one more reference kept in a local variable makes each update a copy (quadratic time), without a wrong result.
- Fast paths, all of which must fall back to the general code: `VM/Eval.lean` (`execFrom`, `callFuncB`, `callFuncS`, `setLoc`, `forLoop`), `VM/Value.lean` (`ownStr`, `methStr`, slots, hashes of texts), `VM/Code.lean` (`iterStep`; its `example`s check constructor numbers used by the C), `VM/Ops.lean` (`sortQuick`, `again`), `VM/Fast.lean` (bytes and texts), `VM/NdArray.lean` (`element?`).
- `VM/Obj.lean`, `pace`: when collections come. Flags cached in classes are refreshed when an attribute of a class changes (same file). `VM/Tree.lean`: compiled code on disk, its version is a hash of the files that decide its meaning.

## What remains, in order (aims are guesses made from profiles, not promises)
1. Regular expressions: 6 times CPython's instructions → 3.5 or better; mean of the 64 about −0.06 (computed). Written, first to land.
2. `itertools`, iteration of dicts, `lru_cache`: 4 to 7 → 3 to 4; mean about −0.04. Written, falls short of the aim: see the table. `combinations`, `groupby`, `filter`, `pairwise` are not done.
3. `pickle`, `struct`: about 5 → 3.5; mean about −0.02. Written; `struct` remains at 2.7 to 4.2.
4. `decimal`: 15 → 7. Written: 12 → 7.5 on additions and products.
5. Reuse of the frame of a call or generator: about −0.10 on the mean. Nothing begun; touches finalizers and the end of calls (`Eval.lean`).
6. Not studied enough for a figure: installation, instances of classes based on C, first collection, second interpreter, memory (56 MB against 14), generators, `math.comb`, a thread started and joined (5 ms against 0.09, an old measure, to be taken again), `strftime` (1.18 times its instructions since `f9a3f1c`).
7. To check on the frozen version: 5 million small lists (18 % fewer instructions announced by `774ee10`); `json.loads` on small texts (12,144 against 4,834 in one trial, probably a first compilation).
8. **The test of the stack** (`stackLowOp`, `VM/Obj.lean`), about 30 instructions for each call, and since the lot on nested values for each item of `map`, `filter`, `zip`, `enumerate` and the like (`askRoom`). Its first part, which finds the limits of the thread, runs once in each thread, but it makes the whole function save registers and reserve room every time: put it in a function of its own. All calls would gain. The lot cost 0.27% on average (64 programs of `tests/speed`, instructions, against `802f330`); above 1%: lines 2.2%, product 2.1%, groupby 2.0%, enum and ast.parse 1.7%, fstring 1.4%, chain and matmul 1.2%.

## Branch `wt/vitesse-gen` (tip `0c9885d`, on `9284390`, 15 commits "wip")
It merges with `acc1534` without conflict (tried with git only, not built). Built once at `d4b7bcf`, then relinked with `559a0dd`. State of the tests on that binary: same results as the pushed branch on 30 files of CPython's suite (17 of them before the relinking); conformance 75 of 76 with and without `LEANPYTHON_GCCHECK`, the last one waiting for `0c9885d`. **Not run**: `test_set`, `test_tokenize`, `tests/capi`, `tests/packages.sh`, the 64 programs.

| Commits | Content | Before → after (CPython), instructions an item | State |
| --- | --- | --- | --- |
| `1f7e9c3` `d3c8623` | `Lib/SreMatch.lean`: matcher on nodes | find 3534 → 530 (934), sub 5276 → 453 (1161), group 8082 → 1474 (1416), thousands | tested; 37,000 lines of random cases equal to CPython on an earlier trial |
| `9aadf0e` `74fba03` `eebcc07` `63c599c` `d4b7bcf` | iterators in one step of C | dict keys 977 → 283 (117), zip 1748 → 979 (220), product 2288 → 1380 (256) | tested |
| `5b5989c` | `lru_cache` called directly | 3548 → 1747 (568) | tested |
| `6fd30a0` `adc9ce4` `585b092` `559a0dd` | `pickle`, usual objects in a row | loads 3894 → 1430 (554), dumps 3104 → 1661 (541) | tested; `559a0dd` corrects a memory fault of `585b092`: never take one without the other |
| `64cb74a` | `struct` in place | unpack 5165 → 3687 (1391), pack 5635 → 3886 (921) | tested before `559a0dd` |
| `51a1329` | `decimal`, GMP's memory from mimalloc | 12,939 → 8,029 (1,072) | tested; also changes `binop` in `Ops.lean` for all classes |
| `0c9885d` | `zip`, `enumerate`, `zip_longest` keep their first tuple, as CPython | | type-checked in part, never linked nor run |

## Replacements of packages (`PythonLib/src`) and leanSpec
- Rules: hidden unless `LEANPYTHON_REPLACEMENTS=1`; limited to what leanSpec needs; what is not supported raises, never an invented value; `tests/replacements.sh` compares them with recorded outputs of the real packages (`-v`: what they refuse). A new feature needs its lines there.
- Known faults: the replacement of `pytest` passes over options that it does not know and takes the value of `-p` or `-o` for a path ("no tests ran", code 5); it should refuse them. The refusals of `pydantic` are shown by `-v`.
- leanSpec: command in `CLAUDE.md`, last full result in README. The heavy tests depend on `NdArray.element?`: when instances got numbered slots (`f325447`), it silently took the general code, and `xmss/test_interface.py` went from 90 to 632 s. `LeanPythonTest/Stdlib.lean` counts since then how often the general code runs. Its times with the replacements and with the real packages, with and without numba, come from the final measure.
