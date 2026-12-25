# Odoo

Odoo Community 20.0 (commit `67190f3f`, unmodified) on this interpreter and on CPython 3.12, with PostgreSQL 16. `tests/odoo/README.md` says how to do it again.

**State.** The campaign on Community is over: its 24 groups of tests were run on four versions, one after the other, each named below; decided on 25 December, they are not run again on the final version, but for `website`, once, to see what the corrections of memory give. Odoo Enterprise is next.

## What was compared

| Check | Result |
| --- | --- |
| Dependencies: `requirements.txt` and `rl-renderPM`, by pip | all installed; `psycopg2`, `lxml`, `Pillow`, `cryptography`, `gevent` and others are native modules |
| A database with 34 applications and their demo data (`apps.sh`), `f3d8c52` | the same 1,064 tables and columns; 184,493 rows, of which 174,639 are equal without dates; the rest is in the contents that change each time (below) |
| 1,839 answers of the server (`web.sh`): windows, views, records, groups, reports, pages of the site, a sale up to the posted invoice; `cfbc955`, a version of the lot before the freeze | all equivalent; nine texts differ: five say the hour, four the port. The limits of memory are Odoo's own, no restart |
| Odoo's own tests (`tests.py`), the 24 groups; `ed43d48` (14 groups), `7234f46` (7), `d8b80c6` (`point_of_sale`), `34b8a42` (`website`, `website_sale`) | 9,775 of 9,778 with CPython's result, in 2.7 times its time; no single version ran them all. The other three: `test_17…` of `base` (below) and two tests of `website` that have 10 seconds for a step |
| `website`, `7234f46` | the interpreter crashed after 322 tests of 458, all as with CPython until then: the collector near the limit of memory, corrected in `ba0a921` |
| `website`, `34b8a42` (the interpreter is the one of `ba0a921`) | under Odoo's limits the group did not finish: 2,560 MB of addresses reached after 38 minutes. With the limit lifted, 454 of 456, at most 1,667 MB resident (CPython 559). A leak of the C API holds part of it: a function that refers to itself by its closure, once given to a C extension, is never freed. Still to be run under the limits with the correction |
| `website`, `c9c3b39`, within Odoo's limits | **456 of 456**, no `MemoryError`, at most 1,015 MB resident and 1,895 of addresses; 3,270 s with other groups beside (CPython alone: 1,515) |
| `website_sale`, `34b8a42`, within Odoo's limits | 378 of 378, 1,775 s against 655, at most 1,232 MB resident, no `MemoryError` |
| The evented server (`evented.sh`), `d8b80c6` | 40,000 connections one after the other, none failed; the memory rises to 549 MB and stays there |
| The web client in Chromium (`browser.sh`), `ed43d48` | the 40 steps as with CPython, none failed; 282 s against 204. An older version failed 7 of them, which led to the fault of `itertools.tee` between threads (corrected in `209e9ba`) |

## Odoo Enterprise

The modules of Enterprise are added to Community's. This repository is public and that code is not free: only numbers, names and differences in our own words are here. On `5c54401`, 25 December 2026:

| Check | Result |
| --- | --- |
| A database with 25 applications and their demo data: 352 modules | no error on either side; the same 1,326 tables and columns, as many rows (213,000); 24 min 20 s against 6 min 53 s (3.5 times). The differences are those that two databases made by CPython have between them, and the order of the two persons told of two leave requests, for which the query of Odoo asks no order |
| 2,275 requests to the server: views, lists, groups, Gantt charts, cohorts, 22 accounting reports (screen, PDF, XLSX), dashboards, documents, printed reports, pages of the site, a sale up to its invoice | 2,271 the same on the database of CPython, 2,272 on ours; 2.9 and 3.0 times CPython's time; no `MemoryError` within Odoo's limits. Three pages show a traceback on both sides, in which a mark is placed as in 3.12.16, where the other side was 3.12.3; the last one is a meeting that ended between the two runs |
| The web client in Chromium: the 41 applications of the home menu, then accounting reports, a planning, a spreadsheet with its formula, a ticket, a subscription, Studio | 58 steps of 58 succeed on both databases, as with CPython; one opens another subscription on our database, of three with the same date, as on a second database made by CPython |
| 21 groups of Enterprise's tests, `968ae92` then `c9c3b39` | under way |

## Known differences

- `base`, `test_17_text_file_index_memory_optimization`: the test wants an optimized method to use 1.5 times less memory than the former one, seen by `tracemalloc`. In CPython the former method takes 3.43 MB, because `b"\n".join` allocates a table of buffers of 80 bytes per item (18,024 items); ours has no such table and takes 1.34 MB. The optimized method takes 2.16 MB in CPython, 1.98 here. The counts are right; the ratio is not there because there is less to gain. Left as it is. Run alone, it fails three times out of three with `ed43d48` and passes three times out of three with `34b8a42`; what changed between them was not looked for.
- `website`, two tests of the editor, by their delay of 10 seconds (`34b8a42`): `test_snippet_translation` fails in the whole group (twice out of twice) and passes alone (three times out of three); `test_website_seo_notification` failed in the whole group and once out of three alone. Both wait for the first rendering of the blocks or of the page templates: 5 to 12 s here, about 1 with CPython.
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
