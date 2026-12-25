# Differences from CPython, and their causes

Commit `85c881c` (code of `ed43d48`). To be completed after each step.


## e30da26, the last version: each thing once

Hash after `strip -s` 174ebbf9…, results in `e30da26/`, script `final2.sh`. No crash but without memory, no wrong value.

| | e30da26 | before |
| --- | --- | --- |
| tests/capi | 38 of 38 | 33 of 33 on e1ccb72 |
| pip.sh | 10 of 10, `pip check` good | the same |
| many.txt, warnings compared | 133 of 133 | the same |
| gevent | 133 files of 135: test__core_timer (fails in CPython's reference only), test__socket (test_sendall_timeout, too slow) | the same |
| greenlet | 1 failure of 172, the known one | 2 on 18f0acb: the second comes by chance |
| uvloop | 2 errors of 532, IPv6 only; test_call_at passed in this one pass | 3 |
| msgspec 0.23.0 | 13 failures of 7,469 (8 `getrefcount` of a text, 5 `id` of equal texts), the 2 errors of CPython too | 17 on 5c6d27e |
| thread programs | 980 runs of 980 good | the same |
| collect.py | level at 80 MB; without `gc.collect()` 118 MB | the same |
| c-dict-tuple | **0 classes stay: corrected** | 100 of 100 |
| limit.py | 46 of 60 good (5 of them with MemoryError), 14 end with status -6: 13 `INTERNAL PANIC: out of memory`, 1 `std::bad_alloc` | 41 of 60 on 69fc463; CPython 60 |

## 18f0acb (the code of `main` 07244e1)

Under way; results in `18f0acb/`. 69fc463, the freeze before it, crashed in uvloop's suite at every run (`uvloop-cell.py`, `69fc463/uvloop-stack.txt`: a class emptied by a collection was read by `settleCells`); corrected here.

| Step | 34b8a42 | 18f0acb |
|---|---|---|
| uvloop's suite, 10 times | as CPython but `test_call_at` | the same, no crash; "Address already in use" twice, because three suites ran at once |
| aiohttp's, SQLAlchemy's, 3 times | 3 errors more, 1 failure more than CPython | as CPython |
| gevent's servers with cycles, 100,000 requests, at most | 533 and 482 MB | 269 and 268 MB, no growth |
| the same without cycles | 103 and 112 MB | 102 and 110 MB |
| `capi-leak/collect.py`, 300,000 dicts made in C, `gc.collect()` after each of 120 rounds | 212 to 1,995 MB | 79 to 80 MB, level |
| the 133 packages, plain and with `gc.set_threshold(200)` and `gc.collect()` at the end | 132 (pyarrow: CPython fell) | 133 and 133 |
| wheels of the ten native packages; pandas, 3 files | 10; 7 fail, 4 more skipped | the same |
| 21 programs with threads and `pool-in-threads.py`, 980 runs | as CPython | the same output, no crash |
| suites of psycopg2, requests, 10 times | as CPython | the same |
| orjson's suite, 10 times | 10 as CPython | 8; two runs have one failure each, in `test_memory.py` (`loads_keys`: 0.1 MiB above its limit of 4 MiB, `dumps_exc`: 1.4) |
| `subprocess.run` alone | 7 bytes a call, 400,000 calls | level from 100,000 to 200,000 calls (20.7 MB) |

**A crash, corrected in e1ccb72** (`main` be05579 is the same code; there `test__hub.py` passes 5 of 5): gevent's `test__hub.py`, 40 of 40 (34b8a42 and 5c54401 pass; 69fc463 and c9c3b39 crash too, 3 of 3). `gevent-hub.sh` does it with two tests in 1.5 s; stack in `18f0acb/gevent-hub-stack.txt`: `sweepSleepers`,
called while the blocks of a list are given back, reads the type of a block that is already free.

**A leak**: a class made by Python that C puts into a dict made by C never ends, even after the dict was given back (`c-dict-tuple/`, 100 of 100; instances and functions end). c9c3b39 and 5c6d27e; with 34b8a42 and
5c54401 a tuple alone was enough. msgspec 0.23.0 does this with each class that it is shown (`msgspec-release.py`: 3,000 of 3,000 stay).

msgspec's own tests, 5c6d27e (CPython: no failure; two errors on both sides, the sdist has no `_core.c` where a test looks): 0.20.0, 0.21.1 and 0.22.0 14 failures (of 6,144 to 6,454 that pass with CPython), 0.23.0 17 of 7,469.
No decoded value is wrong. 8: `sys.getrefcount` of a text is 4294967295 (as in multidict's suite); 5: equal texts of 33 characters are one object (`id`), CPython makes three; 1: one `getrefcount` of bytes under a memoryview is 5, not 3;
in 0.23.0 also the leak above, and 2: `bytearray.__sizeof__` says the length, not the room that was reserved. 0.18.6 and 0.19.0: import and a small use only, their sdists hold no tests.

numpy from its sources: the last digit of one matrix product, as with 34b8a42 (built without OpenBLAS).

**e1ccb72**: gevent 133 files of 135 (the known two), uvloop twice without a crash (the known three of 532), collect.py level at 80 to 81 MB, tests/capi 33 of 33, many.txt 133 of 133 without `-W ignore`, stderr compared too.

`leaks.py` on 18f0acb: 222 operations, two alerts, no leak: alone, 40 parts of 30 s on e1ccb72 (`e1ccb72/long/`), both grow in the first quarter only: aiohttp get 127.5 to 130.3 MB, then level (536,000 turns); uvloop sleep
89.8 to 93.7 MB, then level (4,960,000 turns). CPython grows by 0.2 and 0.1 MB.

orjson's two failures are no loss: `orjson-turns.py` makes the same turn 41 times, the memory is level after the first; each test alone passes 12 times of 12. They need the whole suite, in a process of 290 MB.

## 5c54401 (`main`, after the merge of macOS/ARM64) against 34b8a42

Nothing differs in what was run: `tests/capi/run.sh` (19 ok), wheels of the ten native packages, the 11 steps of `tests/packages.sh` (`tools`), nine of the ten packages from source.
numpy from source was stopped before its end, not measured: a newer version is to be measured whole.

msgspec does not import (tried with 0.18.6, 0.20.0, 0.22.0 and 0.23.0; CPython 3.12 imports 0.23.0): `RuntimeError: Failed to get offset for 'type'`, for every `Struct` with a field. Also a fault of 34b8a42, not new.
Cause: CPython keeps the `PyMemberDef` of `__slots__` behind the class, at `type + Py_TYPE(type)->tp_basicsize`, and their number in `Py_SIZE(type)`; here `Py_SIZE` is 0. `slots/slots.c` and `slots/test_slots.py` show it without msgspec.

## 34b8a42 (code of ba0a921): the same programs again and again

`repeat.py`; results in `34b8a42/`. 21 programs with threads, 30 or 50 times, and `pool-in-threads.py` 50 times: 980 runs, all as CPython. d8b80c6 crashed there: uvloop 4 of 50, asyncio 2 of 50.

- orjson's own suite, three at a time: 9 runs of 10 were killed by the system, memory at its end. One alone passes as CPython. `test_dict_empty` makes 16 million `{}`: CPython 1.6 GB, here more than
  8.9 GB. **A dict that C makes takes 499 bytes here, 72 with CPython** (`capi-leak/empty.c`, `empty.py`; the same on 7234f46); a dict of Python code takes 38. What they took is not given back once they are dropped
  (CPython: 20 bytes each left). With 300,000 at once, 48 times (`capi-leak/rounds.py`): 212 to 425 MB, CPython 15 (this growth comes from the calls of `gc.collect()`, next point); with 1,000 at once, 12,000 times: level at 50 MB.
- **`gc.collect()` after many dicts made in C loses memory** (`capi-leak/collect.py`). 300,000 made and dropped, 120 times: without `gc.collect()` 311 to 324 MB in the second half; with one each time
  212 to 1,995 MB in a straight line, some 15 MB a call; CPython 15 MB. The number of calls counts, not that of the rounds: 48, 204 and 1,008 rounds with 12 calls all end between 425 and 478 MB. The same on
  7234f46. `collect-kinds.py`: nothing grows if no dict is made between two calls, nor with lists made in C, nor with dicts and lists of Python code, nor with 30,000 dicts at once or fewer; with 100,000,
  97 to 121 MB in 80 calls. `orjson.loads` of 300,000 `{}` and `gc.collect()`, 60 times: level, at most 139 MB. The cause in the interpreter was not looked for.
- uvloop's suite, first try: each run waited without end in `test_send_signal`. Not a fault of the interpreter: `nohup` has SIGHUP ignored, children too, and CPython fails the same way.
- uvloop's suite, without `nohup`: `test_call_at` fails in most runs (alone: 7 of 8; CPython 0 of 8). It wants 45 ms between two clock readings and finds 35 to 40. The timer is right (deadline met
  within 1.3 ms); the first `call_at` of the test takes 12 ms, before the first reading. Speed; why this one call is slow was not looked for.
- aiohttp's suite, 15 of its files, 10 times: each run the same, 1219 pass, 5 fail as with CPython; 3 more errors than CPython, in `test_proxy_functional.py`. **`os.fork()` with other threads: its
  `DeprecationWarning`, when warnings are errors, comes out of `fork()`**, the child is there and its pid is lost. CPython drops that error and returns the pid (`fork-warning.py`). In the same program CPython
  warns too while `faulthandler.dump_traceback_later` waits, and we do not.
- SQLAlchemy's suite (engine, base, resultset, session, asyncio), 10 times: each run the same, 2235 pass, 1 fails as with CPython, and `OrderedSetTest.test_pickle`. **`set.__reduce__` and
  `frozenset.__reduce__` take the elements of a subclass without its `__iter__`** (`set-reduce-order.py`): an ordered set loses its order in `pickle`.
  Both faults are on 7234f46 too.

- orjson's suite, one at a time: 10 of 10 as CPython (886 pass, 759 skipped), `test_dict_empty` too.

The rest of the pass on 34b8a42, against 7234f46 and d8b80c6. No regression.

| Step | 34b8a42 |
|---|---|
| gevent's servers, 100,000 requests | 4 of 4 as CPython; with cycles at most 533 and 482 MB, 310 and 301 at the end, as d8b80c6; without, at most 103 and 112 MB |
| suites of greenlet, gevent | 2 of 172 fail (the known two); 133 files of 135, the same two |
| wheels of the ten native packages | 10 of 10 |
| pandas, the 3 files that differ | the same: 7 fail, 4 more skipped |
| the 133 packages | 132 as CPython; pyarrow: **CPython** ended with `terminate called without an active exception`, status -6. Run 200 times each: CPython 6 times, here never |
| from source | the ten compile and run; numpy `FAILED` for its last digit, as before |
| `leaks.py`, 222 operations | ten marked. Four times longer, on both versions: Pillow `draw`, regex `compile`, PyYAML `load`, psycopg2 `decimal date` level out. grpcio, see 7234f46. pandas `merge`, zstandard, `gzip`: levels too, run six times longer on 5c54401 (260, 121 and 90 MB). `subprocess.run`: see below |

`subprocess.run(["/bin/true"], capture_output=True)`: a level, not a loss, with the program of `leaks.py`: 424,000 calls on 34b8a42 grow from 79 to 95 MB in the first 60,000 or so, then stay there. Shorter runs ended inside the growth.
`subprocess/spawn.py` takes the ways apart (60,000 turns, own memory): `posix_spawn` alone is level from 45,000 turns on (21.1 MB), an empty thread slows down (23.1 to 23.5 MB over the last 35,000);
`subprocess.run` alone goes on, slowly: 21.1 to 23.6 MB between 50,000 and 400,000 calls, 7 bytes a call, not explained. Objects are constant, glibc's use too but for a few KB.

## d8b80c6 (code of b13c388): only what its corrections touch

Results in `d8b80c6/`. Everything else keeps its figures of 7234f46, below. No regression.

| Step | 7234f46 | d8b80c6 |
|---|---|---|
| `gevent-stream-cycles`, 100,000 requests, no `gc.collect()` | grows to 1,185 MB and never comes down | at most 542 MB, 309 at the end (CPython 36) |
| `gevent-pywsgi-cycles`, the same | at most 793 MB, 497 at the end; came down once | at most 490 MB, 302 at the end (CPython 37) |
| `gevent-stream`, `gevent-pywsgi`, 300,000 requests | 104 and 114 MB, flat | at most 106 and 116 MB, flat |
| `socketserver`, 400,000 requests | (100,000: 88 to 104 MB) | between 80 and 92 MB after each round, at most 95: no growth |
| psycopg2 pool, 400,000 requests | (100,000: 106 to 153 MB) | between 129 and 157 MB after each round, at most 177: no growth |
| suite of greenlet | 172 run, 2 fail | 1 fails; the other passes by chance: a greenlet dropped after its thread's end still keeps 440 to 595 bytes |
| suite of gevent | 133 of 135 files | the same |
| `leaks.py`, gevent and greenlet | no loss | 8 operations, no loss |
| `threads.sh`; wheels of the ten native packages | 6 of 6; 10 of 10 | the same |
| pandas, the 3 files that differ | 7 fail, 4 more skipped | the same; the 414 others were not run again |

With gevent's `StreamServer`, CPython prints 47 to 129 `ConnectionResetError`, we 0 or 1: clients that leave without waiting for the answer. The number changes from
one run of CPython to the next, so it is most likely a matter of time (a faster server has answered already when the client closes); this was not proved.

## The measure of 7234f46, against that of 85c881c

| Step | 85c881c | 7234f46 |
|---|---|---|
| wheels, tools, packages | 10 of 10, 11 of 11, 133 of 133 | the same |
| sources | 10 compile and run; numpy: a last digit | the same |
| threads | 6 of 6 as CPython; orjson ends at 693 MB | 6 of 6; orjson 88 MB |
| multidict | 11 fail | 5 fail |
| greenlet | 1 fails | 2 fail: the second passed by chance (`PACKAGES.md`) |
| cffi, lxml, Pillow, psycopg2, cryptography | as CPython | the same |
| gevent | 133 of 135 files | the same |
| numpy | 48,157 pass, `test_nditer` 1 fails | the same |
| pandas | 411 of 417 files, 47 fail | 414 of 417, 7 fail (two NaNs); no false `ChainedAssignmentError` |
| servers that last | gevent's two stop at 120,000 and 70,600 requests | 8 of 8 as CPython, 300,000 requests for gevent, memory flat |
| `leaks.py` | 6 kinds of losses, 35 to 224 bytes a turn | 222 operations, no clear loss |

`leaks.py` marks five there. grpcio's `call` and `error`: `error` over 80 parts (156,000 turns) goes from 118 to 133 MB, then takes 0.9 MB in the last 78,000 turns: a level, reached late.
`call` still grew after 178,000 calls (118 to 137 MB). It is not a loss: `grpcio-calls.py` separates the memories (34b8a42). LeanPython's own is flat over 305,000 calls. In glibc's, which
grpc's C code uses, what is in use stays at 2.6 MB and what is free at 19 MB; what grows, 30 to 38 bytes a call, is the part of these free pages that has been touched, so it ends at about 22 MB.
CPython has 1.2 MB free there and stays level. The 20 bytes of `set in list` in C (`capi-leak/leak.py`, 3 runs of 6) are not a loss either: `capi-leak/long.py`, 4 million turns, about 1 MB, then level.
pandas' `merge`, `to_dict`, `to_csv`: less than 1 MB in the second half, and slower and slower. The programs of this folder give what CPython gives. The rest of this page is about 85c881c.

| Step | What differs | Cause | Kind |
|---|---|---|---|
| sources, Pillow | its program stopped: `encoder libtiff not available` | `libtiff-dev` was missing on the machine; CPython 3.12.13 with Pillow compiled there stops with the same message. With `libtiff-dev`: ok. `setup.sh` is corrected | conditions |
| sources, numpy | last digit of `a @ a.T`: 1.2653061224489797, and 1.2653061224489794 in `numpy.out` | no BLAS on the machine: numpy's own loop adds one product after the other, the wheel uses OpenBLAS. The plain sum made with CPython's floats gives ...797, and numpy compiled for CPython 3.12.13 on this machine prints the same line: the two outputs are equal | conditions |
| sources, 7234f46 | the ten compile and run; nine lines `ok`, numpy `FAILED` for that same digit and nothing else (the title of commit a2127dc, "ten of ten", leaves this out) | as above | conditions |
| suite, multidict | 11 failures (13 expected): 10 for the names of keyword arguments, 1 for the references of a text | names of keyword arguments are plain texts here (README). `test_from_kwargs_with_an_equal_str_subclass_key[ci-c-*]` passes in the whole suite and fails alone, see below. So the two of the 13 that pass now are `[ci-c-False]` and `[ci-c-True]` | limit of the README, and a fault |
| suite, greenlet | 172 run, `test_issue251_issue252_need_to_collect_in_background` fails | the main greenlet of a finished thread is kept (README) | limit |
| suite, Pillow | first run: no test played, `test_imagetk.py` could not be read | there is no Tcl on the machine, and `import tkinter` raised `NotImplementedError`, not `ImportError`: see below. With `libtk8.6`, which `setup.sh` now installs: 5583 pass, 141 skipped, 3 xfailed, the counts of CPython on this machine | **fault** |
| suite, gevent | `test__socket`: `test_sendall_timeout` takes 0.32 s, its limit is 0.21 s | slower than the limit: alone, 0.32, 0.34 and 0.33 s, where CPython passes 3 times of 3 | speed, known |
| suite, gevent | `test__all__` (528 tests, 552 expected), `test__core` and `test__execmodules` (more tests skipped) | `cffi`, which gevent's libuv loop needs, was not in the list of `suites.txt`. CPython without `cffi` on this machine gives the same three lines, with `cffi` 552 tests and 1 skipped in the two others. The list is corrected; run again, the three are as CPython | conditions |
| suite, gevent | `test__core`, `test__core_timer`: one error, one failure in CPython's reference, none here | `test__core` passes with CPython on this machine too: the reference holds a failure that does not come each time | CPython's |
| suite, cryptography | `test_ocsp`: 87 pass, CPython's reference has 86 and 1 error | with CPython on this machine 87 pass: the error of the reference did not come again. The other 95 files are the same | CPython's |
| suite, numpy | `test_nditer.test_iter_object_arrays_conversions` fails | it counts the references of an integer, which has no count here (README) | limit |
| suite, numpy | `test_direct` 5 and `test_extending` 1 more skipped | `cffi` was not in the list of `suites.txt`: CPython without it skips the same 6. With `cffi`, both files give CPython's counts (108 pass, 2 skipped). The list is corrected | conditions |
| suite, numpy | `test_cpu_features`: 3 more skipped | the processor of this machine: CPython skips the same 8 here | conditions |
| suite, pandas | `test_merge`: 36 of `test_merge_left_empty_right_empty` | a false `ChainedAssignmentError`: pandas reads `sys.getrefcount(self)` in `__setitem__`, one too low here. See below: **ordinary programs get this warning** | **fault** |
| suite, pandas | `test_timestamp`: 3 of `test_pickle[...tzlocal()]` | a subclass of `tzinfo` with `__reduce__ = object.__reduce__` (dateutil's `tzlocal`) cannot be copied nor pickled: `tzinfo-pickle.py` | **fault** |
| suite, pandas | `test_col.test_contains` | `x in obj`, when `obj.__iter__` raises `TypeError`: CPython replaces the message by its own, `argument of type 'C' is not iterable`; here the first one comes out: `in-not-iterable.py` | **fault**, small |
| suite, pandas | `test_hashtable` 6, `test_algos.test_different_nans` 1 | two NaNs made apart are the same for `is` | limit, known |
| suite, pandas | `test_to_datetime`: 4 more skipped | CPython on this machine has the same counts (1101 pass, 23 skipped): `psycopg2`, for one, is not installed | conditions |

numpy, two notes. `test_multiarray` is as CPython (14,248 pass), `test_tracemalloc` among them: its failure of 23 December was `tracemalloc.start() is not supported`,
from before `tracemalloc` was written. `test_item_selection`, which had one failure (references held by `zip`), passes: in the suite and 3 times alone. So one failure is left,
and with `cffi` the count is 48,157, where CPython has 48,158 on this processor (48,161 in the reference, less the 3 of `test_cpu_features`). These two
numbers are sums of the pass without `cffi` and of the two files run again with it, not one pass.

## The 133 programs with their warnings

`many.py --warnings FILTER` runs them without `-W ignore` and compares stderr too. With Python's default filters (`many-warnings-default.txt`): 133 of 133 are as CPython.
With `-W always` (`many-warnings-always.txt`): 130. The three others:

- `google-api-core`: CPython gives one more warning, about `grpcio-status`. Its environment is shared by all packages and holds `grpcio`; in a new one CPython prints what we print. Conditions.
- `s3fs`, `openai`: `ResourceWarning` at the exit, for the sockets and the event loop of a daemon thread. **A difference of ours**, `daemon-exit.py` here: what a daemon
  thread still holds is destroyed at the exit, and `__del__` runs; CPython leaves it (3 times of 3 each). With the default filters nothing is seen, unless `__del__` does something.

The programs of `many.txt` are short, so this says little about the warnings of a long program: none of them has a line that gives pandas' false warning, below.

## Several threads on the same objects

`threads.sh` (`threads.txt`): cryptography, lxml, Pillow, numpy, orjson, psycopg2; 8 threads for 60 s on the same bytes, texts, arrays, trees and connection. The results
are those of CPython, no exception, no crash, and `sys.getrefcount` of the shared objects has not changed. In a first run Pillow gave 38 exceptions in 148,674 jobs: `save()` keeps
its settings (`encoderconfig`) in the image, and two at once mix them. CPython gives the same exceptions with `sys.setswitchinterval(1e-6)`. The program now saves a copy.

The memory showed two leaks, which one thread is enough to see:

1. **A list in a dict, both made by C code**: about 100 bytes are lost each time such a dict is given up. `capi-leak/run.sh`: of 35 pairs of container and value only this one, with or
   without items in the list; CPython loses none. `orjson.loads('{"t": ["a"]}')` does it: 693 MB after a minute of the test, 19 MB with CPython.
2. **`xpath` of lxml**: 40 bytes each call, straight over 2 million calls (`lxml-xpath-leak.py`); CPython loses none. The cause is not known; `findall` seems to lose some too.

The other jobs of the six packages lose nothing that lasts, one by one (end of `threads.txt`; for psycopg2 and orjson looked at apart).

## gevent stops after 10,000 greenlets

`gevent-spawn-limit.py`: `gevent.spawn(f).get()` again and again ends at the 9998th with `RecursionError` in the hub, then `LoopExit` (3 times of 3, and in three operations of
`leaks.py`); CPython goes on. The message is that of `nested` (`Capi/Direct.lean`: `callDepth` 10,000); the count of C itself does not move (measured with an extension).
By reading, not proved: `stackMoved` (`Capi/Core.lean`) keeps nothing of a stack without a Python frame, takes the hub for a new stack at each return, and gives it the depth of the greenlet
that ends. gevent's own suite cannot show it: a process for each file, too few greenlets in each. **The gravest fault of this list.**

## 200 operations made again and again

`leaks.py` (`leaks.txt` here is its table). What grows in each part of a long run, here and not with CPython, by cause:

| Cause | Bytes each time | Seen in | Small program |
|---|---|---|---|
| a list made by C code, whose last reference the interpreter gives up: in a dict, an attribute, an exception | 90 to 110 | `ujson`, `orjson`, `msgpack`, `yaml.CSafeLoader`, numpy's `__array_interface__`, `RealDictCursor` with an array; probably `ldap` errors | `capi-leak/run.sh` |
| `PySequence_GetSlice` of a list made in C | 35 to 45 | the C program only | `capi-leak/run.sh`, `slice` |
| a dict of `orjson.loads` that holds a float: `{"c": 1.5}`; not `[1.5]`, nor the same dict from `ujson` | 80 | `orjson` | `loop.py "import orjson" "orjson.loads('{\"c\": 1.5}')"` |
| `regex.sub` with a function, from two matches on | 103 | `regex` | `loop.py "import regex" "regex.sub('a', lambda m: '', 'aaa')"` |
| not known | 15 to 65, 120 for `lxml.html` | lxml: `xpath`, `XPath`, `findall`, `iterparse` | `lxml-xpath-leak.py` |
| not known | 85 | `numpy.random.default_rng(1)`; not `normal` | `loop.py "import numpy as np" "np.random.default_rng(1)"` |

Marked `LEAK` in the table but not concluded, since the growth slows down or the turns are few: pandas (`groupby`, `merge`, `csv`, `to_csv`), SQLAlchemy (`core`, `select`), aiohttp, grpcio, `uvloop.sleep`.
Not leaks: `sqlite3` (0.2 and 0.6 bytes); `uvloop.call_later`, a bad operation of ours (cancelled timers wait 100 s, with CPython too; replaced since). The lines without `LEAK` that show many bytes
reached a level and stayed there. In the standard library and the language, nothing leaks **when the results are thrown away at once**: the same
addresses are then taken again and again. With the last 1000 results held (`KEEP=1`), each view of a `bytearray` or an `array` keeps 54 to 59 bytes (`memoryview`, `struct.pack_into`, `from_buffer` of ctypes):
the table `exportTab` of `VM/Buffer.lean`, says the session that corrects it. The rest of this way (`leaks-keep.txt`):

- still growing after 20 parts, CPython flat: `subprocess.run(capture_output=True)` (`subprocess-collect.py`: 1.5 to 3 KB a call, only with `gc.collect()` now and then; cause not known); `yaml.load` 125 to 224 bytes
  (its lists are the known fault; whether that is all is not known); lxml's `iterparse` 33 to 77; `numpy.random` 54 to 74; the lists and dicts of `msgpack`, `ujson`, `orjson`, `regex.sub`, `xpath`, `__array_interface__` as above;
- at a level after a while, no leak: ssl, bz2, asyncio, zoneinfo, logging, aiohttp, uvloop, SQLAlchemy, `merge` and `loc` of pandas, `gevent.with_timeout` (at 177 MB);
- not concluded: `to_csv` of pandas, a call of grpcio, `regex.compile`, `ImageDraw`, `threading.Thread`.

## pandas: a false warning in ordinary programs

`refcount-setitem.py` and `pandas-false-warning.py`, here. In `__setitem__` called by `obj[k] = v`, `sys.getrefcount(self)` is one less than with CPython 3.12
(3 for an object held by one name, 4 there; 2 for a temporary one, 3 there). pandas 3 takes 3 or less for a temporary object. So these lines, inside a function,
warn with `ChainedAssignmentError` here and not with CPython: `self.df["b"] = 1`, `a_list[0]["b"] = 1`, `a_dict["k"]["b"] = 1`, `a_global["b"] = 1`, `self.series[0] = 3`.
The assignment itself is made. With a local variable there is no warning. The programs of `many.txt` and `pip.sh` could not show it: they run with `-W ignore`.

## A module whose system library is missing

`import-without-library.py`, here. Without Tcl, `import tkinter` raises `ModuleNotFoundError`, as it should, until `importlib` is loaded; then `NotImplementedError:
Tcl_FindExecutable() is not available on this platform`. The condition (`nativeCond`) is asked by the fast import (`VM/Eval.lean`), not by `_imp.is_builtin`
(`VM/Lib/Marshal.lean`). By reading, not tried: the same for `_ssl`, `_sqlite3`, `_curses`, `_ctypes`, `_gdbm`, `_dbm`, `readline`, `_uuid`. A program
that writes `try: import tkinter` / `except ImportError` stops, in a container without Tcl.

## Two names of the same text after `**`

`kwargs-same-text.py`, here: a dict with the keys `"a"` and `K("a")` (a class of `str` with another hash), given after `**`. CPython gives both to the
function, traced or not. Here the usual way keeps one of the two values and says nothing; when a trace function is set, the bytecode
(`kwOf` in `VM/Bytecode/Run.lean`) raises `TypeError: got multiple values for keyword argument 'a'`. Why pytest takes the second way when the
file runs alone is not known.
