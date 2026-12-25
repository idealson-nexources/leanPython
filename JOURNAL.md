# Journal

What was done since the project was taken over, day by day, with the decisions and their reasons. Times are UTC. `git log` has the detail; the README says what works now.

## Before: March to April 2026

First engine, for leanSpec: a walk over the syntax tree, about twenty modules rewritten by hand, a stand-in for `pydantic`. Lean 4.29. Then nothing for nine months.

## 21 December 2026: taking over

- New runtime and a library in Python in place of the first engine (`604b0f4`…`f6ffd65`). The former engine is no longer imported, and is kept.

## 22 December: a new core, CPython's own library, the C API

- **Lean 4.37.1** (`040f2c5`).
- **Decision: follow CPython, not leanSpec.** The core is written again on a new tokenizer, parser, compiler and object model (`f325447`). What CPython writes in C is written in Lean after its sources; what it writes in Python is CPython 3.12.16's library, unmodified and inside the binary (`0d145be`).
- Modules in Lean, one after the other: codecs, `re`, `io`, `ast`, `json`, `zlib`, `bz2`, `lzma`, `socket`, `datetime`, `decimal`, `pickle`, `asyncio`, `curses`, `tkinter`. **Decision:** `ssl`, `sqlite3`, `ctypes` and `readline` use the libraries of the system.
- Cyclic garbage collector (`1f23617`), signals, finalizers, weak references.
- **CPython's own suite becomes the reference** (`9c6cd1f`): each difference is corrected or explained.
- CPython's bytecode, made on demand (`0852c13`) and run for code without a source (`faf5628`); `sys.monitoring`, tracing, jumps.
- Compiled code kept in a cache, `.pyc` files (`cc5aa77`).
- **C API** (from `edbb836`): objects that C sees have CPython's layout in memory, so that packages built for CPython load as they are. `cffi` and `Pillow` run in the evening. `libpython3.12` and embedding (`1a2b451`).

## 23 December: real packages, speed

- Ten packages with native code, one fault after another: `numpy`, `lxml`, `Pillow`, `cryptography`, `psycopg2`, `cffi`, `greenlet`, `gevent`, `MarkupSafe`, `python-ldap`.
- **A lesson**: `numpy` loaded without an error and computed wrong values. Since then programs of `tests/packages` print computed values, compared with CPython's (`77c88e4`).
- **Decision: installers may take the wheels made for CPython** (`2905bdb`), once the values were right. Our replacements of packages are seen only with `LEANPYTHON_REPLACEMENTS=1` (`73e5006`).
- Collections look only at what changed (`cc13995`) and come at the same points at each run: counts decide, no clock (`4ae762a`).
- Speed: from 3.34 times CPython's instructions to 2.88 in the day, on 64 programs. Start, generators, calls, compiled code, allocator.
- Asked for by the owner, and landed: `tracemalloc` (`725ff3b`), several interpreters in one process (`ce19d40`), specialized bytecode for display (`59ec45f`).
- **Comparisons of addresses are `opaque`** (`2c332b5`): with an ordinary definition, Lean's logic could prove things that are not true of what runs. `LeanPythonTest/Logic.lean` checks each definition of this kind.
- A child of `fork` no longer waits for a lock that nobody holds any more (`e160ffa`).
- Rehearsal of the final check on `9c7bb0a`: 99.10 % of CPython's 42,871 tests, no crash.

## 24 December: the last faults, the freeze

- `numpy`'s replacement compared with the real one: it gave wrong values in silence. It now follows NumPy 2, and raises for what it does not cover (`47fc4e3`). The same for those of `pydantic`, `yaml`, `cryptography` and others (`b3c4ad3`).
- **Loss of data in plain Python**: `x.__dict__ |= {…}` and `x.__dict__ = x.__dict__` emptied the object. CPython's suite does not test it. Corrected, with functions, exceptions, `partial`, `OrderedDict` (`fa186ba`).
- Real locales, families of sockets, tuples given again by `zip` and `itertools` (`f1c451b`…`45d3566`): what a suite run as root and without locales does not show.
- Classes are made in the same time however many there are (`28415ab`): 4,000 took 0.55 s, now 0.03 s.
- 133 packages of PyPI installed, and used once each, on one commit: all as with CPython (on `64a386c`).
- **Memory without a bound**: closures, classes, generators and sets were not counted for the collector, and its pace ran away with the garbage it had seen: 2.4 GB in a loop of cyclic objects. The place that garbage takes is now bounded, by the memory of the process too (`774ee10`).
- **A crash with several interpreters**: an object that ended while another interpreter ran could be brought back. Found by CPython's `_testembed`, one run in seventeen; the fault happened at every run. A plain Python program with two interpreters could meet it too. Corrected, with a check that stops the program in place of damaging data, and `tests/freed.py`, which finds such faults at once (`6ab1563`).
- **07:05, code freeze: `acc1534`.** `numba`, the new engine of regular expressions and faster `pickle`, `itertools` and `decimal` are left for afterwards: written, not checked enough.
- 07:13, the final check begins.
- Handover: `HANDOFF.md`, `PASSATION.md`, `docs/`, the tools of the final check and of the table of packages, the reasons of the expected failures.
- The three branches of work in progress (`stay`, `wt/vitesse-gen`, `watchers`) are pushed as they are, at the owner's word, so that nothing is lost. They are not merged.

## 24 December, after the first freeze: Odoo, and a second freeze

- **The first measure**, on `acc1534`: 669 parts of 669, 99.39 % of CPython's tests as CPython.
- **Odoo 20**, asked for by the owner: PostgreSQL 16, all dependencies by `pip`, 34 applications with their demo data, the answers of the server and Odoo's own tests, on both interpreters. It found what no suite had found, so the freeze was lifted.
- **What Odoo showed** (`f3d8c52`, 15:09 UTC): writing in the dict of a built-in class through `ctypes`; `sys.monitoring` on one code object that slowed down all the others, 10 to 20 times; the order of sets; the order in which `__iter__` and `__len__` are asked.
- **Memory** (`886e4ca`, 16:15): 3 GB of addresses reserved at the start made the server restart without end; now 120 MB, and `MemoryError` where CPython raises it.
- **The common lot** (`802f330`, 18:56, 40 commits): regular expressions, `pickle`, iterators, `struct`, `decimal`, attributes; 0.843 of the instructions over the 64 programs. Calls between C and Python; `itertools.tee` read by several threads.
- **Found by the checks before that landing**, never on the main branch: a big integer whose words the collector took for a cell (a crash, or a wrong value in silence). `LEANPYTHON_GCCHECK=1` now looks at the header of every block. A pattern without a group that wrote "index out of bounds" though its result was right: the tests now stop at a panic of Lean (`LEAN_ABORT_ON_PANIC=1`).
- **The last lot**: values nested 200,000 levels deep, and code nested deep in a thread with a small stack, raise an error or work, and no longer crash; a thread that C starts can call Python back through `ctypes` in a program without threads.
- **Second freeze: `ed43d48`, 19:30 UTC.** The final check is made again, whole, on three machines.

## 24 and 25 December: the final check, and the corrected lot

- **CPython's suite** on `ed43d48`: 621 of 669 parts as with CPython, 99.41 % of the tests, no crash. **Packages**: 133 of 133, `pandas` 411 files of 417. **Odoo**: the same database, answers and pages; `mail` and `test_mail`, which had failed on the loaded machine, pass.
- **What lasts showed what is short did not.** Programs with threads: a call that waits gave its arguments back while other threads ran, and two of them changed the same count. Now the turn is given up around the C function alone, and no object is touched without it (`tests/turns.py`).
- **`gevent` stopped at its 9998th greenlet**: a C stack left without a frame of Python was taken for a new one when it came back, one call deeper each time.
- **Memory, by five ways**: blocks of lists that C code had made, whose place in the table another block took; a reference that `orjson` takes back without saying so; the table of the views of buffers; mappings given as globals; and what a call of C that never ends, such as the loop of `gevent`, had released: with 100 kB for each request that is stopped, 125 kB a request.
- **How they were found**: 200 operations, each made again and again, then the same with the last thousand results held: a loop that drops its result gets the same address again, and hid the table of the views.
- **`pandas`**: `sys.getrefcount` in special methods, copies of subclasses of `tzinfo`, the message of `in`. **`lake test`** crashed one run in thirty: the collector ran while a program in Lean had other threads.
- **Values nested 100,000 levels deep** in threads with a small stack: 898 operations of 901 answer, none crashes; the calls of C code are counted apart from Python's functions.
- **The end of a program** follows CPython's order: what daemon threads hold is not finalized.
- **The corrected lot: `1a99570`.** The three sessions measure it again.
- **What the check of the lot found**: 666 of 669 parts of CPython's suite the same, two better, and a crash that the lot had brought (`test_type_aliases`): the mark on mappings given to `exec` was looked for in the dict of a class too, where the same field has another meaning. The checks before the landing had no program with both; `test_type_aliases`, `test_type_params`, `test_gc` and `test_weakref` are among them now.
- **Found by Odoo's evented server**, by 15,000 connections one after the other: under `greenlet` the collector never ran by itself. Each change of stack turns it off and on, and its count began again there. The memory went up to 1.2 GB before the bound on the memory of the process made it run.
- **Its correction broke a test of `test_gc`**, which waits for a collection after `gc.enable()`: two versions of it were built and refused by the checks before the third one landed.
- **The last correction: `b13c388`, 03:43 UTC.** CPython's suite is run whole again, the packages and Odoo for what it touches: 667 parts of 669 as on `ed43d48`, two better, none worse.
- **The collector without memory.** Odoo's `website` tests ended with a segmentation fault after 31 minutes and 322 tests of 458. Odoo limits the addresses of its process to 2,560 MB; close to that, the collector's `malloc` gave nothing and its answer was not looked at. A program of ten lines shows it: under a limit it freed nothing without a word, or crashed. All versions had it.
- **The end of a thread.** Found by the same suite run a second time under a limit of memory, though it has nothing to do with it: a class of `test_multiprocessing_fork` crashed 5 times in 160. A thread that gives its turn for the last time hands its heap over (`mi_thread_done`, since `1a99570`), but mimalloc keeps the address in a `pthread` key and reads it again when the thread ends. `tests/capi/turn.c` counts what is left in the keys. The checks before a landing now repeat the tests with threads and processes.
- **`threading.local` gave a thread the values of another**, without a word, in all versions until then. The same class of tests, made a hundred times on the corrected program, failed twice: one run ended with "cannot wait on un-acquired lock", another waited without end and said nothing. With the correction, 200 runs of 200 pass; that the second had the same cause is likely, not proved. The object had one dict, whose contents were exchanged when another thread used it: during an `__init__` in Python a second thread could pass, and the first one then wrote in the attributes of the second; `__dict__` was one object for all; and in the child of a fork, a new thread that got the number of a thread of the parent got its values too. Now each thread has its dict, which the object holds, as in CPython (`tests/conformance/thread_local.py`).
- **All corrected in `ba0a921`** (pushed as `34b8a42`). CPython's suite, whole: the 669 parts have the result of `b13c388`, and none is worse than on `ed43d48`. The session of the packages had met the crash of the ending thread in an ordinary program, threads that each open a `ThreadPoolExecutor`: 3 runs of 25 on `d8b80c6`, none of 150 on `34b8a42`; its 980 runs of programs with threads and native packages do not differ. `main` was moved to it for that.
- **Odoo's `website` no longer crashes, and no longer fits.** After 38 minutes the server is over the 2,560 MB that Odoo allows. Being measured, with CPython beside it, before anything is changed.
- **macOS on Apple processors** (pull request 1, written on a Mac). The same sources, with the numbers, structures and constants of each system; Homebrew's CPython is the reference there. It also corrects things for Linux: two reads outside a block when C objects are freed, signals at the end of the program, the last bits of `math.gamma` and `math.lgamma`.
- **What the check of the port on Linux found**: `PyObject_CallFunctionObjArgs` gave back an address of the stack, because of a `return` between parentheses, in the branch that a Mac never takes. A conformance program showed it at the first run. The same mistake, older and ours, made the `repr` of a date with a time zone lose its `fold=1`. `tests/reads.py` refuses it from now on.
- **Two failures that nobody could make again** (`test_put`, `test_wait` of `multiprocessing`, once each, during that check; 500 runs of each without one since): our own mistake. Runs started twice were to be stopped by a shell function that goes down the tree of processes; its loop variable was not local, so that it signalled the children and left the tests themselves running. A child of `test_put` or of `test_wait` that receives SIGTERM gives the same failure with CPython.
- **Odoo Community is over** (11:06): 24 groups of tests, 9,775 of 9,778 as with CPython, on four versions. **Odoo Enterprise** begins on `5c54401`: a database of 352 modules made without error and equal to CPython's, 2,275 requests answered alike.
- **The three lots of the day are joined**, one after the other: the collector and the limits of memory (`5dc10ee`), the language, `os.fork` and the C API (`3ee2fc3`), cycles through C (`4c92fc9`). Each had passed all its checks alone. Together, two faults showed. The pace of the collections counted what C had and nothing used any more, which put them off (162 MB instead of 87 for 60,000 classes given to C). And, older than the joining, in the last lot itself: near a limit of addresses, with 20,000 objects held by C, the graph of what C has found no room; nothing was collected any more, and the program ended with `MemoryError` or a panic. Found by a new program that puts the two lots together (`numpy` holding lists, 20 to 300 MB under the limit), not by the checks foreseen. Corrected in `6e09a80` and `7529c64`, and all the checks made again: conformance twice, `tests/capi` 28 of 28 with and without the comparison of each collection, both forms of `libpython`, 24 runs of a server under limits, 0.9994 of the instructions over the 64 programs. **Third freeze: `7529c64`, 12:21 UTC.** It went to `main` with one check that fails, which was read too late: `tests/packages/pip.sh` gives nine packages of ten. A loop with greenlets that makes 600,000 cycles has 374,490 of them alive at a time, where the check wants fewer than 360,000 and the versions before had half; the loop alone, in a program of its own, 187,248 and four collections, against 93,624 and seven. Nothing is lost and nothing is wrong but the memory that waits. What C holds no longer counts for the pace (`469e3bd`): both are as before; the checks before a landing now run this program too.
- **CPython's suite on `69fc463`**, whole: 669 parts, 665 as on `5c54401`, 3 better (`test_watchers`, `test_getargs`, `test_descr`), 1 worse: `sys.getrefcount` of a class derived from one written in C showed two references too many, two tests of `test_capi.test_misc`. A line of `known.txt` with too wide an expression would have hidden them; the comparison with the version before showed them. Both corrected in `016b8f4`.
- **A crash that the packages found** on `69fc463`: the suite of `uvloop`, nine times of ten. When a collection ends a class written in Python that C has seen, its cell is emptied, then gets a class that stands in for it; between the two, what brings the cells that C holds up to date read the empty one. It came with the last lot, in which such classes end for the first time. None of the checks foreseen runs that suite: a program of 15 lines made it certain, `tests/capi/test_clear.py` keeps it (nine forms of classes in six containers). Corrected in `18f0acb`; then its suite ten times to the end, 532 tests each. Two of the ten had one error more, `Address already in use`: its tests look for a free port from 50,000 up, and three suites ran at once; CPython does the same with four at once, and one at a time all pass.
- **Tests of Odoo Enterprise 2.7 times slower** on `69fc463` and on `07244e1`, with the right results: 59 tests of `account_accountant` in 526 s in place of 193 (CPython 42). Not the limit of memory, not the number of collections: past a certain one, each cost 1,000 ms in place of 60, to the end. The collector leaves aside what has not changed (its anchors). A `__class__ =` anywhere made it forget all of them, and it made new ones only when there was twice as much to look at as the last time; when that last time was while a function still built the heap, this never came. werkzeug gives a class to responses that Odoo converts. The fault is old: a program of 15 lines goes from 3 ms to 100 on `5c54401` too. The session that works on the collector had corrected it at 11:15, for the next version (`59e0f51`, `2a84a9e`): the class, whole, gives 136 tests of 136 as CPython; the 64 of them that every version ran take 159 s then (alone on the machine), 211 on `5c54401`, 545 on `69fc463`. Why the lots showed it: they moved the moments of the collections, and with these the number that decides. On a short program, one version or the other falls on the slow side, by the size of the data; in Odoo's tests themselves this is deduced, not seen. The 64 programs of the speed measure showed nothing: none has a big heap and asks for collections.
- **A measure that measured itself.** Odoo's session had found that collections take 34 to 41 % of a request with a big heap. The program called `gc.collect()` before each request, which brings the next collection forward, and kept its records in a shell. Measured again without both: 5 %. The time is in the evaluation.

## Decisions that still hold

| Decision | Reason |
| --- | --- |
| The library is inside the binary | one file to install; the price is four tests of `test_embed` |
| Bytecode is not what runs in normal use | the tree is three to five times faster here |
| Numbers and texts compare by value with `is` | they are Lean's values, without an address of their own |
| All interpreters of a process share one lock | Lean's heap is common to them |
| The former engine stays in the repository | asked for by the owner |
| Speed and the last differences go on after the closing | asked for by the owner |
