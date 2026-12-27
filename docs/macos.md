# macOS on ARM64

The same sources give the interpreter on Linux x86-64 and on macOS with an Apple processor. The reference on a Mac is the CPython 3.12.16 of Homebrew
(`brew install python@3.12`): its constants, its numbers of errors, its build variables. Linux on ARM64 is not covered: the assembly of the Linux branch
is for x86-64.

## How the two systems are told apart

- In Lean: `Ffi.isMac`, and `Ffi.plat linux mac` for a value that has two. `linuxErr` turns an `errno` of macOS into the number that a `match` compares.
- In the C of an `@[extern c inline "…"]`: `\n%:ifdef __APPLE__\n…\n%:else\n…\n%:endif\n` (`%:` is `#`, which Lean reads as an argument).
- Nothing imitates Linux: `errno`, flags, structures and constants are those of macOS, and what macOS lacks is absent (`epoll`, `spwd`, `ossaudiodev`…),
  as in CPython there.
- Constants of system modules: `table` and `tableMac` in `Lib/Consts.lean`, the second one written by `tools/mac_consts.py`.

## What differs in the machine

| Subject | macOS, ARM64 | Where |
| --- | --- | --- |
| Large structures | returned through `x8`, not through a first argument: the functions of the C API that return one (`PyStatus`) go through a stub | `returnsStatus` in `Capi/Core.lean` |
| Functions with `...` | every argument after the named ones is on the stack: how many are named has to be known | `fixedArgs` in `Ffi.lean` |
| Small structures with arrays of floats | up to 32 bytes travel in registers (16 on x86-64) | `Lib/Ctypes.lean` |
| Calls that wait | `blocking` puts two words after the named arguments of a variadic function on the stack; no `clock_nanosleep`, `ppoll`, `sem_timedwait`, `accept4`: `nanosleep`, `poll`, `sem_trywait` again and again, `accept` | `blocking` in `Ffi.lean`, `Lib/Time.lean`, `Lib/Mmap.lean`, `Lib/Socket.lean` |
| Turns (GIL) | conditions have no monotonic clock: waits are relative (`LP_WAIT`); `CLOCK_MONOTONIC` is 6, not 1 (`LP_MONO`); the keys of `pthread_getspecific` end at 767, and are not checked (`LP_KEYS`) | `gilPrim` in `Ffi.lean` |
| Threads of the runtime | they are found by `task_threads`, and block all signals from the start, as on Linux: a signal of the process is for Python | `quietRuntime` in `Lib/Time.lean` |
| Data of the C API | Mach-O has no sizes of symbols; `.alt_entry` keeps the prefix with its object | `tools/capi_data.py` |
| `memmem` | Apple's is quadratic on bad cases: ours is used | `search` in `VM/Value.lean` |
| Memory in use | `phys_footprint` of `task_info`, there is no `/proc` | `Gc.lean` |
| Memory given back | `MAP_ANON` is 0x1000 for the tables of the C API (`tablePrim`), of 16 KB at least, which is one page; `malloc_zone_pressure_relief` stands for `malloc_trim` (`tidy`). Written on Linux, not tried on a Mac | `Capi/Core.lean`, `Capi/Collect.lean` |
| First stack | 256 MB, written in the program by Apple's linker | `lakefile.lean` |

## Libraries of the system

`openLib` looks for Homebrew's libraries by path (`/opt/homebrew/opt`, then `/usr/local/opt`): OpenSSL (`openssl@3`), SQLite (`sqlite`, or the
system's), `gdbm`, Tcl/Tk 8 (`tcl-tk@8`). Without the first, third or fourth, `ssl`, `_gdbm` or `_tkinter` is absent. libffi, ncurses and `readline` are the
system's; the last one is libedit, as with Homebrew's CPython. Symbols are searched in what `openLib` opened before
the program itself, and the program shows only the C API (`onlyCApi` in `lakefile.lean`): Lean's own OpenSSL is linked in, and was taken for Homebrew's.

## Build data

`tools/dev_files.py --darwin`, run by Homebrew's Python, writes `PythonLib/src/_dev/files/darwin/` and `build_vars_darwin.py`; `_dev` and
`_sysconfigdata__darwin_darwin.py` choose them. The oldest macOS is 11.0, for our program (`oldestMac` in `lakefile.lean`) and for the extension modules.

`python3 tools/libpython.py` makes `libpython3.12.dylib` alone: there is no static library on macOS. It must hold no allocator of its own: even a weak
reference to a symbol that `libleanshared.dylib` does not export takes the object from Lean's archive (see `LibPython.lean`).

## Tests

- `./test_conformance.sh` takes `NAME.darwin.out` before `NAME.out` where CPython prints something else on macOS; `only_linux` names the programs that are skipped.
- `./test_cpython.sh` takes the tests and their modules in C from Homebrew's CPython (`PYTHON=` for another one): nothing is downloaded.
- `tests/capi/missing.sh` builds the stand-ins for the symbols that those modules want and that we do not have.
- `tests/final`, `tests/speed` and `tests/build.sh` are for Linux only.
- `malloc_zone_statistics` still counts big blocks that were just freed: `tests/capi/leak.c` adds up the small blocks in use instead.
- macOS marks freed memory, glibc does not: a read outside a block, or after its end, shows here first.

## Results

On 25 December 2026, on an M1 Pro with macOS 27.3, against Homebrew's CPython 3.12.16:

| Check | Result |
| --- | --- |
| `./test_conformance.sh` | 149 programs pass, none fails, 6 are for Linux |
| `tests/capi/run.sh` | 31 of 31 |
| `tests/embed.sh` with `libpython3.12.dylib` | same output as CPython |
| `LIMIT=120 T=900 JOBS=6 ./test_cpython.sh` | 41,922 tests, 84 fail (0.2 %), 1,723 skipped, no crash; `tests/cpython/known.txt` has a reason for each (85 failed in the whole run; the last one, in `test_format`, was corrected after it, and the files that write numbers were run again) |
| `lake test`, `./test_leanspec.sh`, `./test_leanspec_imports.sh` | pass (19 of 19; 105 pass, 15 expected failures) |
| leanSpec's own tests | 2,792 pass, 29 fail: they want the native prover; with it, 2,821 pass |
| `tests/packages/pip.sh` | the 10 native packages work, same output as CPython; `psycopg2` with a PostgreSQL 16 server (`PGDSN`) |

35 of the 438 files give no result: they are for another system, or want a resource or a module that was not there. `long double` has 8 bytes on ARM64, hence
`tests/packages/cffi.darwin.out` and `numpy.darwin.out`, recorded from CPython. Not run on macOS: `tests/packages.sh` (packages compiled from source).

## Checked on Linux after the port

The port was written and tested on a Mac. Before it was merged it was built and checked on Linux x86-64: conformance with and without `LEANPYTHON_GCCHECK=1`, the tests in Lean,
`tests/capi`, embedding with the shared and the static library, leanSpec's scripts, the ten native packages from PyPI, and the files of CPython's suite that it touches, beside
the version before it. The 64 programs of the speed measure take 1.0014 times the instructions.

- **One fault, for Linux only**, in the branch that a Mac never takes: `act (← if isMac then pure va else return …)`. Such a `return` leaves the whole function, so
  `PyObject_CallFunctionObjArgs` gave back an address of the stack to every extension module. `tests/reads.py` refuses this now. What is written for two systems must be run on both.
- `math.gamma` and `math.lgamma` follow CPython's own sum since the port: on Linux too, the last bits are now CPython's (they were not, on some of 81,000 values).

## The three lots of 25 December, checked on a Mac

Three lots came after the port was merged: the collector and the limits of memory, the cycles that go through C, differences of the language. They were written on Linux; everything was
run again on a Mac from `07244e1`. Memory asked with `mmap`, the threads counted for the warning of `os.fork`, the constants of `errno` and `socket`, memory given back: as they should be.
`fault_damaged` (the reports of `faulthandler` when memory is damaged) gives the same output as on Linux and is no longer skipped. macOS refuses to lower `RLIMIT_AS`, with CPython
too: `memory_limit`, `memory_collect` and `memory_calls` say nothing here. Corrected:

- **`PyFrame_New`** made the slots of a frame for the function as it was compiled, and ran its bytecode, which may have more: a write outside an array, when somebody looks at specialized
  instructions or when names have a comparison of their own. Free variables were read outside an array too. Not only on macOS (`tests/capi/newframe.c`).
- **`%.3g`**: the C library of macOS leaves zeros when a half is rounded to them (`1.50e+03` for 1505). CPython has its own code. `NumFmt.noZeros` takes them off.
- **Classes of `OSError`**: `linuxErr` let numbers of macOS through that stand for something else on Linux (103, 104, 108, 110, 111, 114, 115), and did not know `ENOTCAPABLE`.
- **A program given as `/dev/fd/N`**: all that open it share its position on macOS, and the search for an archive had moved it.
- **`kqueue`**: the child of a fork does not have the queues of its parent; their objects are closed there.
- **`_thread.interrupt_main`** took the numbers of signals up to 64; there are 31.

The last five were there since the port. The check of the failures against `known.txt` had been made with a script that found nothing, whatever it read:
`tests/cpython/unexplained.py` does it now, and was seen to find them. **Run the suite in the foreground**: a shell lets what it starts with `&` ignore SIGINT, and
`test_generators` and `test_pdb` then fail, with CPython too.

## Checked on Linux before `macos-check` was merged

On 25 December, joined to `main` (`c9c3b39`) and to the corrections of two crashes, on Linux x86-64 with CPython 3.12.16. `PyFrame_New` had the same fault there: with `c9c3b39`,
`tests/capi/run.sh python3.12 newframe` stops. The seven new programs print under CPython on Linux what was recorded on macOS. Conformance passes with and without
`LEANPYTHON_GCCHECK=1`, `tests/capi` 33 of 33 in both ways, `lake test`, the checks of the source, embedding (shared and static), the ten native packages, the suites of `gevent` and
`uvloop` but for their known failures; the speed is the same (0.999, 64 programs). leanSpec's scripts pass (19 programs, 105 imports). CPython's whole suite is for the final check, after the merge.

What was asked for:

```bash
git fetch origin && git checkout macos-check
tests/build.sh
./test_conformance.sh
LEANPYTHON_GCCHECK=1 ./test_conformance.sh
tests/capi/run.sh python3.12
for t in reads writes cells turns; do python3 tests/$t.py; done
lake test
OUT=$PWD/.lake/cpython-check LIMIT=120 T=900 ./test_cpython.sh
python3 tests/cpython/unexplained.py .lake/cpython-check
```

Then embedding (`tools/libpython.py`, `tests/embed.sh`, shared and static), `tests/packages/pip.sh`, leanSpec's scripts, and `tests/speed` against `07244e1`.

| What runs on Linux too | Where | What to look at |
| --- | --- | --- |
| slots, free variables and first line of a frame made by C code | `VM/Capi/Frame.lean` | `tests/capi/run.sh python3.12 newframe`. With a build of `07244e1` (`LEANPYTHON=` names it) it should fail: this was not tried on Linux. Packages made with Cython call it: `lxml`, `gevent`, `numpy` |
| an archive is recognized with `open` and `pread`, for ordinary files only | `Interpreter/Core.lean` | `./test_conformance.sh program_descriptor` (a file and a pipe by `/dev/fd/N`, a named pipe, an archive); `test_cmd_line_script test_zipapp test_zipimport test_runpy` |
| `site` is loaded before every program, unless `-S` | `Interpreter/Core.lean` | `./test_conformance.sh site_loaded`, `test_site test_venv test_embed`; the time of a start, with and without the cache |
| the address in a `repr` is `hex(id(x))`, without zeros before it | `VM/Ops.lean`, `VM/Capi/Capsule.lean`, `VM/Capi/Observe.lean` | `./test_conformance.sh address_text` |
| the greatest signal is `maxSig`, 64 as before | `VM/Lib/Thread.lean` | `./test_conformance.sh signal_range`, `test_threading test_signal` |

`linuxErr`, `noZeros` and `kqueue` change nothing on Linux: their programs (`errno_classes`, `printf_zeros`, `fork_kqueue`) must pass all the same. The outputs of the new programs were
recorded from CPython on macOS and should be the same on Linux: if CPython 3.12.16 prints something else there, record `NAME.out` from it, and keep the present one as `NAME.darwin.out`.

`unexplained.py` is new. On Linux too, look at what it names before anything is added to `known.txt`: a failure that has no line there is a fault until CPython, on the same machine, says otherwise.
`main` has since changed the collector (`VM/Gc.lean`, `VM/Value.lean`); the merge has no conflict, but the two were never run together: build and run the tests once more after it.

## `main` of 26 December, checked on a Mac

`b780162` was built and run on a Mac, five lots after the last check. What was found:

- **A write in freed memory, on Linux too.** When `PyType_FromSpec` or its kind cannot make a type, `dropType` (`VM/Capi/TypeApi.lean`) freed the block of the type and then its
  `mro`, whose first item is the type itself: its references were counted in a block that was given back. macOS takes the page away, and `tests/capi/test_faults.py` stopped with a
  segmentation fault, 9 times of 12; Linux says nothing. The type now leaves its `mro` first.
- **`_PyRuntime`** is there. Its locks have another size than on Linux and move what follows them: `tools/capi_data.py` has both numbers (`LOCKED`), and measures again those of the
  system where it runs.
- **A program that embeds the interpreter** and gives no path looked for `python3` in `PATH`, and could take another Python for itself. macOS tells a program its path
  (`_NSGetExecutablePath`), and CPython does not search then: `test_embed.test_init_setpath` and `test_init_setpythonhome`.
- `tests/capi/test_hasslot.py` never ended, with CPython either: a signal each millisecond ends each wait for the GIL (5 ms) before its time on macOS, so the main thread never asks
  for it. One signal each 20 ms there.
- Outputs of macOS: `docs_signatures` and `library_copies` name functions of Linux; `fork_warnings` needs none of its own any more.

Then, on this Mac: `tests/capi` 49 of 49 (`faults` 40 times more), conformance 204 of 204, also with `LEANPYTHON_GCCHECK=1`, 7 more for Linux only; `lake test`, the checks of the source,
`tests/embed.sh`, leanSpec's scripts and its own tests (2,792 pass, 29 want the native prover), nine of the ten packages of `tests/packages/pip.sh`
(no PostgreSQL server for `psycopg2`). CPython's suite: 41,922 tests, 56 fail,
each with its reason; it was run before the correction of the path of a program that embeds. With CPython's sources beside: `test_peg_generator` passes, 3 of the 71 tests of `test_embed` fail,
as on Linux. To run the suite in the background, give SIGINT its default action first.

## `main` of 26 December, later: `4954732`

Built and run on a Mac after pull request 6. What was found:

- **It did not build**: `LP_WAIT` (`VM/Ffi.lean`), a macro that only macOS uses, had a variable `w_`, the name that the code around it had taken since for the thread that waits.
- **After `gc.collect()` the next collection could come too late, on Linux too**: a hundredth of the usual pace had no bound, and the pace goes to millions of objects when there is little
  garbage. CPython's tests wait for 10,000 lists at most: `test_gc.test_bug1055820c` and `d` failed here once the heap had passed a power of two. 8,000 at most now, but for a big heap
  (`gcNear`, `tests/conformance/gc_soon_after.py`, which fails with older versions).
- **Heaps when memory is short** (`mi_heap_theap`, `mi_heap_main`): Lean's `mimalloc` for macOS has both, and the first two words of the answer are the thread and the heap, as on Linux: none of
  1,000 new heaps would be refused. Tried with the allocator alone, in a program in C; `memory_calls` and `memory_heap` still say nothing on macOS.
- Tests: outputs of macOS for `fault_sent` (number of SIGBUS) and `stat_result_made` (fields of `os.stat`, name of UTC); `spec_in_package` asks for the real path of its directory.

Then, on this Mac: conformance 236 of 236, also with `LEANPYTHON_GCCHECK=1`, 7 more for Linux only; `tests/capi` 54 of 54, `lake test`, the checks of the source, `tests/embed.sh`, leanSpec's scripts
and its own tests (2,792 pass, 29 want the native prover). CPython's suite: 41,922 tests, 55 fail, each with its reason. Not run: `tests/packages`, `tests/speed`, `test_embed`, `test_peg_generator`.

## `main` of 26 December, at the end of the day: `5ead612`

Built and run on a Mac; `b25a4ef` too, some hours before, where nothing had to be corrected. What was found in `5ead612`:

- **Static objects of built-in types in extension modules** (`Guest`) were looked for in ELF files only: on macOS a static `float` had the value `object()`. `writtenData` (`VM/Capi/Mem.lean`)
  reads the segments of a Mach-O file too.
- **`tests/capi/test_guest.py` stopped half-way, on Linux too**: `PyObject_CallFunction` with `"N"` and a tuple takes the tuple for the arguments, so `frozenset` raised a `TypeError`, with CPython as
  well, and nothing after it was compared. `"(N)"` now; the rest gives CPython's output on macOS.
- `tp_basicsize` of the types of `_ctypes`: those of macOS (`macSize`, `VM/Capi/Core.lean`), where `long double` has 8 bytes.
- Tests: `fields.c` depended on the order in which the compiler evaluates arguments (the annotations of a function are a tuple in CPython until the dict is asked for; here always the dict);
  `typefields` leaves out three classes that macOS has in no module; `deflate_bytes.darwin.out`: the header of gzip names the system, the rest is the same, and all of it is what CPython writes with Apple's zlib.

Then, on this Mac: conformance 254 of 254, also with `LEANPYTHON_GCCHECK=1`; `tests/capi` 60 of 60, `lake test`, the checks of the source, `tests/embed.sh`, leanSpec's scripts and its own tests
(2,792 pass, 29 want the native prover). CPython's suite: 41,922 tests, 26 fail, each with its reason; it was run before these corrections, and `test_capi`, `test_ctypes`, `test_sys`, `test_zlib`, `test_gzip`, `test_threading` and `test_descr`
once more after them. Not run: `tests/packages`, `test_peg_generator`, 70 of the 71 tests of `test_embed`.

Speed against `b25a4ef` (`tests/speed/mac`, two runs): 0.98 of the cycles for the mean of the 64 programs, 2.13 to 2.19 times CPython's. Fewer instructions: `json.loads` and `pickle.loads` 0.83, `ast.parse` 0.87;
more: `json.dumps` 1.05. Memory at the end, in MB, for CPython, `b25a4ef` and `5ead612`: 200,000 instances of five attributes 43.7, 102.0, 64.4.
Pull request 8 also said that `str+=` had become 1.24 times slower and that imports took less memory. **Both were wrong**: one binary found its modules in the cache of compiled code, the other did not (next section).

## `main` of 26 December, in the evening: `a169d97`

Built and run on a Mac. No fault of the interpreter was found; three tests were for Linux only:

- `path_objects_in_errors.darwin.out`: `O_CLOEXEC` has another number. `builtin_members` named the encoding of the environment. `tests/embed.sh` takes `darwin` for `linux`.
- `tests/final/handoff.py` says WRONG for a lock that is on its way to a thread, and stops: it wants what was true before `98e2737` (such a lock was taken for all others). Brought up to date since, on Linux: its 24 checks pass.

Conformance 266 of 266, also with `LEANPYTHON_GCCHECK=1`; `tests/capi` 60 of 60, `lake test`, the checks of the source, `tests/early.py`, `tests/embed.sh`, leanSpec's scripts and its own tests (2,792 pass, 29 want the native
prover). CPython's suite: 41,922 tests, 24 fail, each with its reason. `test_embed` with CPython's `_testembed`: none of 71 fails, 5 are skipped. Locks: `lock_given`, `lock_handoff` and `with_interrupted` 12 times each,
six at once; 300 programs whose threads wait for the end of the main one, 16 at once: all well. Not run: `tests/packages`, `test_peg_generator`.

Speed: 2.24 times CPython's cycles (one run), the same as before.

**Fill the cache of compiled code before a measure of memory.** The very same binary took 44.5 MB for many modules in `.lake/build/bin` and 53.0 elsewhere. The place itself has no part in it: `PYTHONDONTWRITEBYTECODE=1`
was set, so nothing could be written in the cache, and the name of an entry holds the path of the module (`Tree.cached`), which follows the binary. The one in `.lake/build/bin` found what the tests had written before, the other
nothing. Code that is read from the cache has no tree for a function before its first call; code that was just compiled and is not written keeps them all (`Tree.again`).

| MB at the end | CPython | cache full, either place | nothing cached, writes forbidden, either place |
|---|---|---|---|
| nothing imported | 6.5 | 8.7 | 9.4 |
| `asyncio` | 15.7 | 24.4 | 28.7 |
| many modules | 27.3 | 39.6 | 54.7 |
| 200,000 instances | 43.3 | 64.7 | 65.3 |

Many modules take 0.20 s with a full cache, 0.8 s without, 0.14 s with CPython. The instructions of `str+=` follow the cache too (9.56 million with it, 8.12 without), but not when the same kind of loop runs alone: not explained.

## `main` of 27 December: `5bba825`

Built and run on a Mac: nothing to correct, in the interpreter or in the tests.

Conformance 272 of 272, also with `LEANPYTHON_GCCHECK=1`; `tests/capi` 61 of 61, `lake test`, the checks of the source, `tests/early.py`, `tests/embed.sh`, `tests/final/handoff.py` (24 of 24), leanSpec's scripts and its own
tests (2,792 pass, 29 want the native prover). CPython's suite: 41,922 tests, 24 fail, each with its reason. `test_embed` with CPython's `_testembed`: none of 71 fails, 5 are skipped. Not run: `tests/packages`, `test_peg_generator`.

Speed against `a169d97`, each binary with a full cache of its own, two runs: 0.99 to 1.00 of the instructions for the mean of the 64 programs, 2.09 to 2.14 times CPython's cycles. `json.dumps` takes 0.78 of the instructions, a class
that is made 0.92, `deepcopy` and an enum 0.94. Memory is the same (39.8 MB for many modules, 24.2 for `asyncio`, 64.4 for 200,000 instances; CPython 27.2, 15.5, 43.6).
In `run64.py` the instructions of `sort`, `sort.key` and `encode` move by 10 to 20 % and more from one run to the next, with the same binary: measure them alone before a word about them (`sorted` alone: the same to 1 %).

## `main` of 27 December, later: `e281e6d`

Built and run on a Mac: nothing to correct, in the interpreter or in the tests.

Conformance 287 of 287, also with `LEANPYTHON_GCCHECK=1`; `tests/capi` 64 of 64, `lake test`, the checks of the source (`tests/texts.py` too), `tests/random_texts/compare.py` (none of 12,000 differs), `tests/early.py`, `tests/embed.sh`,
`tests/final/handoff.py` (24 of 24), leanSpec's scripts and its own tests (2,792 pass, 29 want the native prover). CPython's suite: 41,922 tests, 21 fail (24 on `5bba825`), each with its reason. `test_embed` with CPython's `_testembed`:
none of 71 fails, 5 are skipped. Not run: `tests/packages`, `test_peg_generator`.

Speed against `5bba825`, each binary with a full cache of its own, two runs: 1.00 of the instructions for the mean of the 64 programs, 2.12 to 2.20 times CPython's cycles. Memory is the same to 1 % (40.0 MB for many modules, 24.4 for
`asyncio`, 64.6 for 200,000 instances; CPython 27.5, 15.5, 43.5). Texts alone: `encode()` of ASCII takes half the instructions, `encode("latin-1")` 1.11, `decode()` of UTF-8 that is not ASCII 1.035.

## Differences left

- A thread made by C code has 512 KB of stack: Python stops there with `RecursionError` at about 400 calls, CPython after 800. Threads made by Python have the
  usual limit.
- `nis` is absent.
