# C API, embedding, native packages, several interpreters, the collector's pace, numba

State: commit `acc1534`. How things are designed is in `LeanPython/VM/Capi/README.md`, what works and the limits in `README.md`; this page says what they do not.

## How it holds together, and what to read
- **C API** (`LeanPython/VM/Capi/`): start with `Core.lean`: `toC`, `fromC`, `api`, `callC`, then `mirrorFree` and `endSleeper` (how a block ends). `Type.lean`, `Slots.lean`: classes in both directions. `Collect.lean`: what C objects hold, for the collector. Then the file named after the family of functions.
- **Embedding**: `Interpreter/Embed.lean` (`Py_Initialize`, `PyConfig`), `LibPython.lean`, `tools/libpython.py` (makes the two libraries), `python -m _dev install` (headers, `python3.12-config`).
- **Several interpreters**: `VM/Capi/Subinterp.lean`, `State.lean`, `VM/Lib/Interps.lean`. One lock and one heap for all; `enterInterp` exchanges the contents of the global cells.
- **Collector**: `VM/Gc.lean` (the search) and in `VM/Obj.lean` `pace`, `bulky`, `collect`, `runPending`. `Gc.tick` counts births and only sets a flag; a collection starts at the next safe point. Two rules decide: `pace` (number of births, from what the last collection looked at, garbage not included) and `bulky` (memory of the process: twice what it had after the last collection, and 256 MB). `bulky` is what bounds the memory. Under a limit of addresses it also sees that the search has its place (`Gc.room`, [how](runtime.md)). What grows with the heap and serves the collector is raw memory, taken by `lend`, never an object of Lean, which ends the process when it finds no place (`Gc.Keys` is a set of addresses for this). Births are counted while the collector is off too, and `gc.enable` leaves the count alone (`gcSwitch`): greenlet calls `PyGC_Disable` and `PyGC_Enable` at each change of stack. A count that began again there never came to its end, and `bulky`, which is asked every 1,024 births, was often not asked either: no cycle was freed in a program of gevent, 15 KB for each request of Odoo. Only a collection may begin the count again (`gcSoon`). `gc.enable` of Python and `gc.set_threshold` bring the next one nearer without losing the count (`gcHasten`), for a program may wait for it from there on; one whose time came while the collector was off waits for a few thousand objects more, or it would be over before the program begins to wait. This holds for one collection of two: a program that calls them again and again would otherwise do nothing else, or never collect. With threshold 0 the count goes on, and only the collection is refused (`runPending`). `tests/conformance/cycles_switched.py`.
- **What ended** (`VM/Value.lean`): the end of an object puts its key in `deadKeys` / `deadObjs`, or in `awayKeys` / `awayObjs` if another interpreter than its own runs. The high 16 bits of the key tell whose it is.
- **Native packages**: no code for a package by name in the C API. `tests/packages/*.py` are programs whose output is compared with CPython's.

## Short ways
Most calls of the API by an extension begin and end in C. These are done without a value of Lean:
- **From C to C** (`Direct.lean`): `direct` calls a type (`type_call`: `tp_new`, `tp_init` if the result is an instance), a bound function of C, or an object with its own `tp_call`; `directMethod` a method by its name; `directAttr` gives a bound function, or an `AttributeError`, as a block whose value is made when somebody asks for it (`readBound`, `rawFields`). Each asks the slots at the moment of the call: a slot that belongs to Lean (`stubP`), a class of a class statement (`PyLean_subtype_dealloc`), a metaclass, a type with a `tp_vectorcall` take the long way, which `noWay` stands for. What Lean has to know of an object, it learns when it meets its block: nothing is told, from any thread. The depth is counted (`nested`).
- **Answers that are kept**: `PyDict_GetItem` for a key made of classes and small ints (`memoPrim` in `Dict.lean`), valid as long as the dict has its `ma_version_tag` and no class has ended; the value and the address of what a cell of a closure holds (`cellSeen`), so that a crossing compares words.
- **Hooks**: `hasMore` tells whether a value has anything for `moreFill` and `moreFree`. A new hook for another kind of value must be named there.
- **Values given back** (`takeC`): new lists, tuples, texts, bytes and ints that nobody else has end there, item by item, without being entered in a table.
- **`M` without boxes**: a `USize` or `Float` that crosses a bind of `M` is allocated (60 instructions). `fromC`, `inC`, `callDef`, `callV` are written as `.of do` over `BaseIO (Res α)`, where it is not.

## Rules that cost time to learn
1. Ask `hasEnded`, `endedKeys` or `waitingObjs` before you use an address or a key; never read the four lists (`tests/cells.py` refuses it).
2. Counting references in a freed block is silent: it repairs itself, except where the address looks like a count that ran over (one place of the heap in sixteen). A crash that comes "sometimes" may be a fault of every run: build with `tests/freed.py` instead of repeating the program.
3. The address of a weak reference may be that of a bound method, which is a value and not a cell: a check must ask "was the block given back", not "is it a cell".
4. A new global cell goes in `VM/Lib/Interps.lean` (one for each interpreter) or in `VM/interp_cells.txt` (common, with the reason).
5. Just after a collection the process still holds the pages that it freed. Taken as the starting point, that doubles the bound each time: hence `Gc.giveBack`, only when the process grew by more than a quarter, since it costs system time.
6. In the loops of the collector no local function: it becomes a closure, allocated at each turn. Write an `@[inline]` function outside.
7. Counts of instructions (callgrind) do not see the kernel: compare user and system time too. Measure the second run: the first one compiles the library and writes the cache.
8. For measures of memory or of speed, set `MIMALLOC_PAGE_FULL_RETAIN=0` for all the binaries compared.
9. A result belongs to the binary that gave it. Two faults of the last lot were found because the checks were run again on each new build.
10. A package that imports and runs may compute wrong values: compare the values with CPython's.
11. With `LAKE_ARTIFACT_CACHE`, the C files in `.lake/build/ir` may be missing or old; the `.trace` file of the module names the right one. Give `tools/libpython.py` the same `LAKE_*` variables as the build, or it builds everything again.
12. `_dev install` says nothing if libpython was not made; a program may then load the one of the system.
13. CPython's own C test modules (`_testcapi`, `_testinternalcapi`, `_testembed`) are built apart, from CPython's source, and never shipped.
14. Under `LEANPYTHON_GCCHECK=1` two threaded tests of `test_weakref` pass the time limit; they pass without it.
15. A function that C may call without the GIL (`PyThreadState_New`, `PyInterpreterState_Main`, `Py_AddPendingCall`…) takes it for a moment (`anyhow`, `Capi/State.lean`), or touches memory of C only: even reading a global cell counts what it holds. `tests/capi/turn.c` calls them from four threads at once.

## Not done, in this order
1. **numba**, next section.
2. **Two figures to measure again on `acc1534`**: the message of `774ee10` gives 5,652 million instructions for a list of 5,000,000 lists (6,923 before), measured on an earlier build of the lot. And short loops of `json.loads` seemed dearer in one test (12,144 a turn against 4,834); `json.loads` itself did not change in the 64 programs, so a guess: that test counted a first compilation.
3. **A class that C code has seen never ends** (3 KB): let its type end with it. Start in `Type.lean`, where a class gets its type.
4. **Speed of calls to C**: an empty call takes 0.59 µs, 0.05 in CPython (measured before the last lots). Start at `callC`, `calmIn`, `calmOut`.
5. **Cost of a collection** for each object that it looks at: about 1,100 instructions before the last lot, not measured since.
6. Embedding: a `pyvenv.cfg` beside the program that embeds.
7. C API: `PyFunction_SetVectorcall` (raises `NotImplementedError` now); `mm_class` in the blocks of `PyCMethod`; `_ctypes.PyObj_FromPtr(id(text))`; 7 tests of `_testinternalcapi`.
8. Watchers of dicts, functions and code objects, and PEP 523 (`_PyInterpreterState_SetEvalFrameFunc`). Watchers of types exist (`Watch.lean`); `Dict.lean` and `Frame.lean` hold the functions that refuse the others. A draft, never compiled as a whole, is in the last commit of the branch `watchers` (`1854977`).

## numba (0.68.1)
Why it crashes: see "Known faults" in `README.md`. A correction exists in the branch `stay`, five commits on `acc1534`, not merged. Neither its types nor a build were checked since it was put on `acc1534`; before, on the lot of the C API, numba's examples gave right values without a workaround.
- `a4e1a3b`, the correction (`Core.lean`, `Collect.lean`, `Ops.lean`, `Objects.lean`, `Ctypes.lean`, `Builtins.lean`): the block of a function or descriptor that C let go "sleeps" with its fields (`staysFull`, `heldBits`, `emptySleeper`) until the object ends, so the address stays good; a module keeps what it lent while `sys.modules` has it (`keptMods`); `id()` of a class is the address of its type (`classPlace` reserves the place at the first question). With `tests/capi/borrow.c` and `test_borrow.py`.
- `4e734a7`: `id()` of `None` and the other constants, and the notes for `Capi/README.md`.
- `a2eaaa7`: the test. `53833cd`, `7cd4638`: two limits in `README.md`.

To finish: types and build (`emptySleeper` and `frameGone` now follow each other in `endSleeper` and `mirrorFree`); all of `tests/capi`; `tests/freed.py` once, since it changes who owns a sleeping block; 100,000 functions of C, then of classes, made and dropped without growth beyond item 3; `test_ctypes`; numpy's own suite (176 of 180 files as CPython, the 4 others explained); the cost of the start and of `id()`; leanSpec's `xmss/test_interface.py` with the real numba; then remove the fault from `README.md` and make one commit.

## What checks it
- Always: `python3 tests/cells.py`, `tests/reads.py`, `tests/writes.py`, `tests/turns.py` (silent when right), `./test_conformance.sh`.
- C API: `LEANPYTHON=<binary> tests/capi/run.sh <CPython 3.12> [name ...]`; packages: `tests/packages.sh`, `tests/packages/pip.sh`.
- Embedding: `tools/libpython.py`, `python -m _dev install DIR`, `tests/embed.sh DIR/bin/python3.12-config [static]`.
- Interpreters: `./test_conformance.sh interp_ended interp_basic interp_state`, `./test_cpython.sh test__xxsubinterpreters test_interpreters`.
- Collector: `./test_conformance.sh cycles_collected cycles_bounded`, the second also by hand with numbers of living objects (`cycles_bounded.py 100000 1000000`); `./test_cpython.sh test_gc test_weakref`; all of conformance with `LEANPYTHON_GCCHECK=1`; and once a lot, the interpreter of `tests/freed.py`.
- Speed: `tests/speed` (64 programs, in instructions). Not in the repository: a loop that mixes eleven kinds of cycles for 60 s and prints the memory (flat at 111 to 115 MB on `acc1534`). `cycles_bounded.py` holds the same eleven kinds.
