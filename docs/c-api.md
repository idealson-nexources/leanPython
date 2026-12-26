# C API, embedding, native packages, several interpreters, the collector's pace, numba

What a call costs, and what could be done about it: [c-api-cost.md](c-api-cost.md).

State: commit `acc1534`. How things are designed is in `LeanPython/VM/Capi/README.md`, what works and the limits in `README.md`; this page says what they do not.

## How it holds together, and what to read
- **C API** (`LeanPython/VM/Capi/`): start with `Core.lean`: `toC`, `fromC`, `api`, `callC`, then `mirrorFree` and `endSleeper` (how a block ends). `Type.lean`, `Slots.lean`: classes in both directions. `Collect.lean`: what C objects hold, for the collector. Then the file named after the family of functions.
- **Embedding**: `Interpreter/Embed.lean` (`Py_Initialize`, `PyConfig`), `LibPython.lean`, `tools/libpython.py` (makes the two libraries), `python -m _dev install` (headers, `python3.12-config`).
- **Several interpreters**: `VM/Capi/Subinterp.lean`, `State.lean`, `VM/Lib/Interps.lean`. One lock and one heap for all; `enterInterp` exchanges the contents of the global cells.
- **Collector**: `VM/Gc.lean` (the search) and in `VM/Obj.lean` `pace`, `bulky`, `collect`, `runPending`. `Gc.tick` counts births and only sets a flag; a collection starts at the next safe point. Two rules decide: `pace` (number of births, from what the last collection looked at, garbage not included, nor the blocks of C, though each costs as much as one to four cells: counted, they made the collections of a program of greenlets half as many, with twice the garbage) and `bulky` (memory of the process: twice what it had after the last collection, and 256 MB). `bulky` is what bounds the memory. Under a limit of addresses it also sees that the search has its place (`Gc.room`, [how](runtime.md)). What grows with the heap and serves the collector is raw memory, taken by `lend`, never an object of Lean, which ends the process when it finds no place (`Gc.Keys` is a set of addresses for this). Births are counted while the collector is off too, and `gc.enable` leaves the count alone (`gcSwitch`): greenlet calls `PyGC_Disable` and `PyGC_Enable` at each change of stack. A count that began again there never came to its end, and `bulky`, which is asked every 1,024 births, was often not asked either: no cycle was freed in a program of gevent, 15 KB for each request of Odoo. Only a collection may begin the count again (`gcSoon`). `gc.enable` of Python and `gc.set_threshold` bring the next one nearer without losing the count (`gcHasten`), for a program may wait for it from there on; one whose time came while the collector was off waits for a few thousand objects more, or it would be over before the program begins to wait. This holds for one collection of two: a program that calls them again and again would otherwise do nothing else, or never collect. With threshold 0 the count goes on, and only the collection is refused (`runPending`). `tests/conformance/cycles_switched.py`.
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
1. **Two figures to measure again on `acc1534`**: the message of `774ee10` gives 5,652 million instructions for a list of 5,000,000 lists (6,923 before), measured on an earlier build of the lot. And short loops of `json.loads` seemed dearer in one test (12,144 a turn against 4,834); `json.loads` itself did not change in the 64 programs, so a guess: that test counted a first compilation.
2. **A type written in C never ends**, `PyType_FromSpec` included: CPython frees a heap type that nothing refers to. Start at `newType` in `Type.lean` and at `ours` in `typeC`. (Classes made by a metaclass written in C do: `tests/capi/test_meta.py`.)
3. **Speed of calls to C**: an empty call takes 0.59 µs, 0.05 in CPython (measured before the last lots). Start at `callC`, `calmIn`, `calmOut`.
4. **Cost of a collection** for each object that it looks at: about 1,100 instructions before the last lot, not measured since.
5. Embedding: in `libpython` Lean starts with the interpreter, not when the library is loaded, for the seed of `PyConfig` must be known before the first hash. What C may call before is of three kinds (`unstarted`, `later`, `startsLean` in `Capi/Core.lean`); a new one goes into `tests/early.py`, which checks that it touches no value of Lean, and into `before` of `tests/embed/embed.c`. The third kind settles the seed: a function that hosts call before `PyConfig` should not be of it. Where a program finds its library is in `Interpreter/Places.lean`, after `getpath.py`; that of the installation above a static program, in `installation` (`Interpreter/Core.lean`).
6. C API: `mm_class` in the blocks of `PyCMethod`.
7. PEP 523 is done, with limits that raise (README, Known limitations; `Capi/Frame.lean`, `evalHook` in `Eval.lean`; `tests/capi/evaluate.c`). Not tried: `torch.compile`.
8. **The node of a list** could go the way of those of dicts: its address in the block, found by that of the cell, would save two entries of three.

## numba (0.68.1)
numba relies on three things that CPython allows and does not promise. How each is held is told in `Capi/README.md` ("What C may keep without a reference", "`id()`").
- It keeps the address of a function without a reference, as long as the function lives, and reads its fields: the block of a function or descriptor sleeps with
  them (`staysFull`, `keepFull`, `emptySleeper`). `m_self` is owned by the sleeping block only if its own block would go (`staysAt`).
- It keeps what it borrowed from a module: the block of a module stays with what it lent while `sys.modules` has it (`keptMods`, given back by `settleAll`).
- It gives `id()` of exception classes to C as an address. `classPlace` reserves the place of the type at the first question (1 KB), and `typeC` fills it.
  **The number must not change while the class lives**: the place has to be as large as what `typeC` will ask, so the metaclass and its bases are looked at.
  `test_borrow.py` compares the addresses of all classes of the interpreter before and after C sees them, and those of metaclasses written in C.

Nothing tells the end of a class that C code has not seen: places are looked through when there are twice as many as the last time (`sweepPlaces`, from 1024). `test_leak.py` has a case for each of these.

## Watchers of dicts, functions and code objects
`Capi/Observe.lean`, and `Watched.lean` for the hooks that the common code calls. Nothing may cost more in a program that has none, so that no write looks at a table:
- **Dicts.** The mark 128 of a cell (`m_other`, see the list in `Value.lean`) says that the dict is watched. It is tested with the marks that `cellTake` and `cellSet` tested already, by the same instruction. `watchTake` keeps the content that is about to be changed; `watchSet` compares it with what is written (`changes`), puts the old content back, calls the watchers, then makes the change again on what they left. A write to a watched dict costs in proportion to its size. What replaces everything at once is told before it happens (`tellDict`): `clear`, and the copy of a dict into an empty one.
- **Functions and code objects** are told where they are made (`newFunc` in `Eval.lean`, `mkCodeT` in `Compile.lean`) and changed (`renew` in `Objects.lean`). A `class` statement goes through `__build_class__` while functions are watched, as if a program had replaced it: only then is there a function for its body.
- **The end** comes through a weak reference: it is told before the next statement, when nothing is left of the object. The block that C knows is taken out of the table and given to another object, which has the name and the `id` of the first (`standIn`, `adopt`). But what the collector found together with something to finalize is told of first, whole: only the collector says which (`intact`, `VM/Value.lean`), never what stands at the place of the object, which others may have had or may have by now. `tests/capi/told.c`.
- `tests/capi/test_watch.py` compares the order of events with CPython's.

## Cycles that go through blocks
A block of a list, of a function, of a cell owns the blocks of what it holds, so a cycle may go through blocks alone. `Collect.lean`, `graphOf`:
- It begins with the objects that C tracks, and with every block that something holds (`noteAwake`) and that may hold others (`holds`).
  A block is a node with its count; each reference that another node has to it is taken off; what is left is a reference of C (a static variable, a field of an object
  without `tp_traverse`, an argument of a call that goes on), and the block stays, at its address, with what it holds.
- Every reference that a block owns must be told (`mirrorRefs`, `lentRefs`), or it counts as one of C and its cycle stays for ever; one told twice would end an object in use.
- An address told as a number (`PyLong_FromVoidPtr`, `id()` of a proxy) keeps the block as long as something else has the object, not longer (`dropTold`).
- After a full collection that ended something, the blocks asleep are looked at again (`tidy`): those of what it ended would wait for the next one.
- The type of a class written in Python (`fOurs`) is such a block, that begins with the reference of its class (`cref`). `noteAwake` counts the sleeping blocks of each type, whose
  reference to it keeps nothing alive. The cells are emptied before C code frees what goes with them, and that code asks for the type: it finds the bases, the name and no attribute (`husk`).
- What C code has a block for gets back a content of its kind as soon as its cell was emptied (`CWorld.void`, `leaveVoid`), before anything else runs: an empty dict, list or set, a function without
  defaults and globals, a finished generator, as after `tp_clear` in CPython; an iterator is finished too, which keeps what it has there. Two things read such cells: the settling of the dicts that Lean changed since C ran (`syncOutAll`), and the `tp_dealloc`
  of an object that has no `tp_clear`. An object whose state only its own module knows (`opq`: a deque, a `partial`) stays empty: C code that uses one from such a `tp_dealloc` would crash.
- Nothing is allocated for a node: a full collection takes 1 µs for each block that C holds, 3 µs for each class that it has seen, 660 instructions for each block that sleeps, and nothing more in a program that gave nothing to C.
- `tests/capi/test_cycle.py`: 70 kinds of objects given to C in 8 ways, and kept by it in 3.

## What an object takes
Bytes for each of 300,000 objects that an extension makes and holds (resident memory of the process), on `06e0b1d`; `before` is `d47f877`, `looked at` is after Lean has asked for the value:

| Made by C | CPython | before | now | before, looked at | now, looked at |
| --- | --- | --- | --- | --- | --- |
| dict | 72 | 467 | 118 | 467 | 260 |
| dict with a key | 201 | 575 | 391 | 575 | 391 |
| set | 235 | 547 | 355 | 547 | 355 |
| list | 72 | 102 | 102 | 446 | 446 |
| list with an item | 88 | 134 | 134 | 492 | 492 |
| tuple with an item | 56 | 102 | 102 | 214 | 207 |
| text of 10 letters | 72 | 118 | 118 | 244 | 237 |
| bytes, 10 | 56 | 118 | 118 | 237 | 230 |
| int | 40 | 102 | 102 | 102 | 102 |
| float | 40 | 86 | 86 | 86 | 86 |

- **A block**: 48 bytes of prefix, the fields of CPython, and what `malloc` rounds up: 112 for a dict. An object that Lean has not looked at has nothing else (`PyList_New`, `PyDict_New`): a new function that makes an object should leave it so, `read` makes the value when it is asked for.
- **Once looked at**: a cell, a value, and one entry of the table of mirrors, 32 to 64 bytes since a table is between a quarter and half full after it grew. The node of a list (`addNode`) adds 128 bytes, two more entries, and two copies of the items; those of dicts and sets are gone, but for instances of subclasses.
- **What comes back**: the tables shrink, and are not of `malloc`, whose threshold (`M_TRIM_THRESHOLD`) goes up to twice the longest block that was ever freed. A full collection frees the blocks of all objects that ended, then `tidy` gives back the pages that are free between two blocks. `tests/capi/test_room.py` checks sizes, rounds, and what the blocks of dicts and sets say.

## What checks it
- Always: `python3 tests/cells.py`, `tests/reads.py`, `tests/writes.py`, `tests/turns.py` (silent when right), `./test_conformance.sh`.
- C API: `LEANPYTHON=<binary> tests/capi/run.sh <CPython 3.12> [name ...]`; packages: `tests/packages.sh`, `tests/packages/pip.sh`.
- Embedding: `python3 tests/early.py` after `lake build libpython`; `tools/libpython.py`, `python -m _dev install DIR`, `tests/embed.sh DIR/bin/python3.12-config [static]`.
- Interpreters: `./test_conformance.sh interp_ended interp_basic interp_state`, `./test_cpython.sh test__xxsubinterpreters test_interpreters`.
- Collector: `./test_conformance.sh cycles_collected cycles_bounded`, the second also by hand with numbers of living objects (`cycles_bounded.py 100000 1000000`); `./test_cpython.sh test_gc test_weakref`; all of conformance with `LEANPYTHON_GCCHECK=1`; and once a lot, the interpreter of `tests/freed.py`.
- Speed: `tests/speed` (64 programs, in instructions). Not in the repository: a loop that mixes eleven kinds of cycles for 60 s and prints the memory (flat at 111 to 115 MB on `acc1534`). `cycles_bounded.py` holds the same eleven kinds.
