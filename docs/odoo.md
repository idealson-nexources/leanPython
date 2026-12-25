# Odoo

Odoo Community 20.0 (commit `67190f3f`, unmodified) on this interpreter and on CPython 3.12, with PostgreSQL 16. `tests/odoo/README.md` says how to do it again.

**State.** The figures below come from several versions of 24 December, each named; the measure of the frozen commit, on a machine of its own, will replace them. They show what was seen, not what the frozen version gives.

## What was compared

| Check | Result |
| --- | --- |
| Dependencies: `requirements.txt` and `rl-renderPM`, by pip | all installed; `psycopg2`, `lxml`, `Pillow`, `cryptography`, `gevent` and others are native modules |
| A database with 34 applications and their demo data (`apps.sh`), `f3d8c52` | the same 1,064 tables and columns; 184,493 rows, of which 174,639 are equal without dates; the rest is in the contents that change each time (below) |
| 1,839 answers of the server (`web.sh`): windows, views, records, groups, reports, pages of the site, a sale up to the posted invoice; `cfbc955`, a version of the lot before the freeze | all equivalent; nine texts differ: five say the hour, four the port. The limits of memory are Odoo's own, no restart |
| Odoo's own tests (`tests.py`), 22 groups of 24; `ed43d48`, `7234f46` and, for `point_of_sale`, `d8b80c6` | 8,943 of 8,944 with CPython's result; the other one is the known difference below. About 2.9 times CPython's time. `mail` and `test_mail`, where 19 tests had failed on a loaded machine, pass on a calm one: it was their delay |
| `website`, `7234f46` | the interpreter crashed after 322 tests of 458, all as with CPython until then: the collector near the limit of memory, corrected in `ba0a921` |
| `website`, `ba0a921` | no crash, but the group does not finish within the 2,560 MB of addresses that Odoo allows: 0.9 GB of memory after 10 minutes, 1.2 after 30, 2.2 after 45, most of the rise during `TestUi`, which drives a browser; the first `MemoryError` comes after 38 minutes (`tests/odoo/results/website-memory-lp4-run1.txt`). The run was stopped by our own probe and does not count. Not known yet: what holds the memory, and how much CPython needs. `website_sale` comes after |
| The evented server (`evented.sh`), `d8b80c6` | 40,000 connections one after the other, none failed; the memory rises to 549 MB and stays there |
| The web client in Chromium (`browser.sh`), `f3d8c52` | 33 steps of 40; what failed led to the fault of `itertools.tee` between threads (corrected in `209e9ba`), not run again since |

## Known differences

- `base`, `test_17_text_file_index_memory_optimization`: the test wants an optimized method to use 1.5 times less memory than the former one, seen by `tracemalloc`. In CPython the former method takes 3.43 MB, because `b"\n".join` allocates a table of buffers of 80 bytes per item (18,024 items); ours has no such table and takes 1.34 MB. The optimized method takes 2.16 MB in CPython, 1.98 here. The counts are right; the ratio is not there because there is less to gain. Left as it is.
- Contents that change from one creation of a database to the next, with CPython too: colours drawn at random, keys, passwords, the time spent, the order of `Etc/…` time zones (hashes of texts, unless `PYTHONHASHSEED` is set).

## What Odoo asks of an interpreter

Found with Odoo, corrected since, and worth keeping in mind:

- **The dict of a built-in class is written through `ctypes`** (`odoo/_monkeypatches/_cpython.py`): see `docs/runtime.md`.
- **`sys.monitoring.set_local_events` on a code object of `safe_eval`**: other code must not pay for it. Before the correction everything ran 10 to 20 times slower after the first evaluation.
- **Address space.** Odoo sets `RLIMIT_AS` to 2,560 MB and compares the size of its process in addresses (`psutil`'s `vms`) with 2,048 MB: an interpreter that reserves gigabytes makes the server restart without end.
- **The order in which protocols are called.** `Query.__iter__` fills what `__len__` reads: `tuple(x)` must take the iterator before it asks for the length.
- **The order of sets**: it shows in the views (order of hidden fields).
- **Threads that share an iterator.** The bus and the pages read the same `itertools.tee` in several threads: what an interpreter puts aside during a call (here, "this iterator is being read") belongs to the thread, not to the process.
- **Time.** The tests that drive a browser give each step 10 seconds, and some requests 60 seconds: a server that is too slow fails tests that have nothing wrong.
- **Memory.** `test_memory` of the cache wants five dictionaries of records in less than 32 MB.

## Speed

Seconds for the 1,839 answers, on a machine that did other work at the same time (compare the orders of magnitude, no more): CPython 176; `f3d8c52` 1,098; `cfbc955` 669. Memory of the server after them: 1,046 MB, CPython 332; addresses 1,759 MB, CPython 529. `docs/next-speed.md` says where the time and the memory go, and what comes next.
