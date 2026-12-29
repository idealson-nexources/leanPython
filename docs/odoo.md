# Odoo

How to do all this again on a new machine: [odoo-again.md](odoo-again.md).

Odoo Community 20.0 (commit `67190f3f`, unmodified) on this interpreter and on CPython 3.12, with PostgreSQL 16. `tests/odoo/README.md` says how to do it again.

The times on this page were taken with the cache of compiled code in use, and full but for the first start of a version: 12.5 s for this one with `b25a4ef`, 5.2 to 5.8 for those that followed. The cache is kept one per version of the interpreter, and `PYTHONDONTWRITEBYTECODE` was not set.

**On the version of the end, `0e6b00f` (28 and 29 December): each test has the result it had with `b25a4ef`, but one that changes by chance with CPython too; no crash, and the server is no slower.** The lines "The end" below give the figures.

**State: both campaigns are over (25 December 2026).** In short:

| | Community | Enterprise |
| --- | --- | --- |
| Database with demo data | 34 applications, the same tables and rows but for what changes at each creation | 25 applications, 352 modules, the same |
| Server | 1,839 answers, all equivalent | 2,275 answers, 2,271 and 2,272 alike, the others explained |
| Browser | 40 steps of 40 | 58 steps of 58 |
| Odoo's own tests | 24 groups, 9,775 of 9,778 as with CPython; the two of `website` pass since, with `c9c3b39` | 21 groups, **4,146 of 4,147** as with CPython |
| Time against CPython (tests) | 2.7 times | 2.8 times (the seven groups measured alone) |

No single version ran everything: each line below names its own. The groups of Community were not run again on the final version, but for `website`.

## What was compared

| Check | Result |
| --- | --- |
| Dependencies: `requirements.txt` and `rl-renderPM`, by pip | all installed; `psycopg2`, `lxml`, `Pillow`, `cryptography`, `gevent` and others are native modules |
| A database with 34 applications and their demo data (`apps.sh`), `f3d8c52` | the same 1,064 tables and columns; 184,493 rows, of which 174,639 are equal without dates; the rest is in the contents that change each time (below) |
| 1,839 answers of the server (`web.sh`): windows, views, records, groups, reports, pages of the site, a sale up to the posted invoice; `cfbc955`, a version of the lot before the freeze | all equivalent; nine texts differ: five say the hour, four the port. The limits of memory are Odoo's own, no restart |
| Odoo's own tests (`tests.py`), the 24 groups; `ed43d48` (14 groups), `7234f46` (7), `d8b80c6` (`point_of_sale`), `34b8a42` (`website`, `website_sale`) | 9,775 of 9,778 with CPython's result, in 2.7 times its time; no single version ran them all. The other three: `test_17…` of `base` (below) and two tests of `website` that have 10 seconds for a step |
| `website`, `7234f46` | the interpreter crashed after 322 tests of 458, all as with CPython until then: the collector near the limit of memory, corrected in `ba0a921` |
| `website`, `34b8a42` (the interpreter is the one of `ba0a921`) | under Odoo's limits the group did not finish: 2,560 MB of addresses reached after 38 minutes. With the limit lifted, 454 of 456, at most 1,667 MB resident (CPython 559). A leak of the C API holds part of it: a function that refers to itself by its closure, once given to a C extension, is never freed. Run since under the limits: next line |
| `website`, `c9c3b39`, within Odoo's limits | **456 of 456**, no `MemoryError`, at most 1,015 MB resident and 1,895 of addresses; 3,270 s with other groups beside (CPython alone: 1,515) |
| `website_sale`, `34b8a42`, within Odoo's limits | 378 of 378, 1,775 s against 655, at most 1,232 MB resident, no `MemoryError` |
| The evented server (`evented.sh`), `d8b80c6` | 40,000 connections one after the other, none failed; the memory rises to 549 MB and stays there |
| The web client in Chromium (`browser.sh`), `ed43d48` | the 40 steps as with CPython, none failed; 282 s against 204. An older version failed 7 of them, which led to the fault of `itertools.tee` between threads (corrected in `209e9ba`) |
| **A sample again, `82c36f9`** (26 December): ten groups (`base`, `test_base`, `test_http`, `web`, `website`, `mail`, `test_mail`, `product`, `crm`, `hr_holidays`) | 4,992 of 4,994 with CPython's result. `test_17…` of `base` differs, as before; `test_cloc_user_space` of `web` passed here and failed with CPython by an error of the browser: alone, it fails with both, three times out of three. `website` 456 of 456 within Odoo's limits, 1.8 times CPython's time (2.2 with `c9c3b39`, which had other groups beside), the two tests with short delays included |
| The server in one process (`drive.sh`), `82c36f9` against `e30da26`, median of three | processor time of the requests 44.4 s against 51.7 (CPython 13.1): 3.4 times CPython in place of 4.0; memory at the end 587 MB against 673 (309); addresses 821 against 957 (365) |
| **The last check, `b25a4ef`** (26 December, `main`: identity by address, the short end of the blocks of C): the same ten groups | **4,992 of 4,994**, the same two apart. Alone, three times each: `test_17…` fails here and passes with CPython; `test_cloc_user_space` fails twice out of three on both sides. 1.3 to 3.4 times CPython's time; no crash, no `MemoryError` |
| 1,839 answers of the server, `b25a4ef`, on the database of CPython | 1,835 the same, 192 s against 75. The other four were there before: a time spent up to the request, and three tracebacks of pages that fail on both sides, with a mark as in 3.12.16 where the other side is 3.12.3 |
| The server in one process, `b25a4ef` against `82c36f9`, median of three | processor time of the requests 40.7 s against 40.9 (CPython 12.6): 3.2 times CPython; memory at the end 510 MB against 556 (303); addresses 695 against 818 (359) |
| The evented server, `b25a4ef` | 15,000 messages received once and in order, 15,000 connections, none failed; 397 MB at the end |
| **The end, `0e6b00f`** (28 December): the same ten groups, one after the other, nothing beside | **4,993 of 4,994** with CPython's result; the other is `test_17…`, as before. `test_cloc_user_space` fails here as with CPython this time; alone, twice each: CPython fails twice, this version once, `b25a4ef` twice. 1.5 to 4.2 times CPython's time, measured on another day. Nine groups took 10 to 30 % longer than with `b25a4ef` two days before: that was the machine. In turn on the same day, `crm`, `product` and `test_mail` take from 1 % more to 11 % less than with `b25a4ef` |
| 1,839 answers of the server, `0e6b00f`, on both databases | 1,835 the same on each, the same four apart; 191 s against 74 and 200 against 82 |
| The web client in Chromium, `0e6b00f`, on both databases | 40 steps of 40, none failed; 274 s against 213 and 281 against 213 |
| The server in one process, `0e6b00f` against `b25a4ef`, in turn, nothing beside, median of three | processor time of the requests 48.9 s against 53.3 (CPython 16.0; all three slower than on the 26th): 3.1 times CPython; memory at the end 487 MB against 501 (302); addresses 664 against 695 (359) |
| The evented server, `0e6b00f` | 15,000 messages received once and in order, 15,000 connections, none failed; 386 MB at the end |

## Odoo Enterprise

The modules of Enterprise are added to Community's. This repository is public and that code is not free: only numbers, names and differences in our own words are here. On `5c54401`, 25 December 2026:

| Check | Result |
| --- | --- |
| A database with 25 applications and their demo data: 352 modules | no error on either side; the same 1,326 tables and columns, as many rows (213,000); 24 min 20 s against 6 min 53 s (3.5 times). The differences are those that two databases made by CPython have between them, and the order of the two persons told of two leave requests, for which the query of Odoo asks no order |
| 2,275 requests to the server: views, lists, groups, Gantt charts, cohorts, 22 accounting reports (screen, PDF, XLSX), dashboards, documents, printed reports, pages of the site, a sale up to its invoice | 2,271 the same on the database of CPython, 2,272 on ours; 2.9 and 3.0 times CPython's time; no `MemoryError` within Odoo's limits. Three pages show a traceback on both sides, in which a mark is placed as in 3.12.16, where the other side was 3.12.3; the last one is a meeting that ended between the two runs |
| The web client in Chromium: the 41 applications of the home menu, then accounting reports, a planning, a spreadsheet with its formula, a ticket, a subscription, Studio | 58 steps of 58 succeed on both databases, as with CPython; one opens another subscription on our database, of three with the same date, as on a second database made by CPython |
| 21 groups of Enterprise's tests; `968ae92`, a version on trial (`enterprise_web`, `account_accountant`), `c9c3b39` (the other 19) | **4,146 of 4,147** with CPython's result, the suites in JavaScript included; the 37 tests that fail with CPython fail here too. No crash, no `MemoryError` within Odoo's limits. 1.5 to 3.3 times CPython's time in the seven groups that ran alone, 2.8 together; the other durations are only indicative. The one that differs: `test_knowledge_article_commands_tour`, below |
| **The last check, `b25a4ef`** (26 December): 12 of these groups, the longest and those that had differed, each alone on the machine | **2,928 of 2,930** with CPython's result; the 36 that fail with CPython fail here too. No crash, no `MemoryError`. 2.2 times CPython's time together. The two that differ: `test_knowledge_article_commands_tour`, as before, and `test_shop_floor`, which fails by chance with CPython too, both below. The memory of `sign` was not measured again |
| **The end, `0e6b00f`** (29 December): the same 12 groups, one after the other, nothing beside | **2,930 of 2,930** with the result of `b25a4ef`, 2,928 with CPython's: the same two differ, the same 36 fail on both sides. No crash, no `MemoryError`; at most 933 MB resident and 1,978 of addresses, in `sign`. 2.1 times CPython's time together, measured on another day |
| 2,275 requests, `0e6b00f`, on both databases | 2,272 the same on each; 272 s against 121 and 291 against 133 |
| The web client in Chromium, `0e6b00f`, on both databases | 58 steps of 58 on ours, 57 on CPython's, none failed; 341 s against 265 and 351 against 276. The step apart: the home page of the site showed an error of the browser with CPython, not here; seen once, cause not looked for |

### A slowdown found on the way, and corrected

`e281e6d` (27 December) gave the same results, but the server took 30 % more processor time for the same requests (62.7 s against 48.3 for `b25a4ef`, in turn). Eight tests of `mrp_workorder`, one of `knowledge` and two of `hr_payroll` then failed by their delay of 10 seconds, with another lane of tests beside; six of `mrp_workorder` still did with nothing but that class, twice, where `b25a4ef` had none. The cause: when a container let a reference go, the interpreter looked into the whole object to see whether a finalizer was in it, even if the object lived on. Odoo deletes a reference to its registry a thousand times, 3.8 ms each. Commit `1320307` asks first whether the object ends. With that line alone, the three groups gave as many failures as `b25a4ef` the same evening, in the same time.

## Known differences

- `base`, `test_17_text_file_index_memory_optimization`: the test wants an optimized method to use 1.5 times less memory than the former one, seen by `tracemalloc`. In CPython the former method takes 3.43 MB, because `b"\n".join` allocates a table of buffers of 80 bytes per item (18,024 items); ours has no such table and takes 1.34 MB. The optimized method takes 2.16 MB in CPython, 1.98 here. The counts are right; the ratio is not there because there is less to gain. Left as it is. Run alone, it fails three times out of three with `ed43d48` and passes three times out of three with `34b8a42`; what changed between them was not looked for.
- `website`, two tests of the editor, by their delay of 10 seconds (`34b8a42`): `test_snippet_translation` fails in the whole group (twice out of twice) and passes alone (three times out of three); `test_website_seo_notification` failed in the whole group and once out of three alone. Both passed in the whole group with `c9c3b39` (one run). Both wait for the first rendering of the blocks or of the page templates: 5 to 12 s here, about 1 with CPython.
- `knowledge` (Enterprise), `test_knowledge_article_commands_tour`, `c9c3b39`: fails four times out of four, three of them alone on the machine; passes four times out of four with CPython. The browser waits 10 seconds for a field that is no longer there. The requests up to there are the same, with the same contents, all answered without an error, but not in the same order: one more list arrives after the answer that opens the field, where it arrives before with CPython. The same with `b25a4ef`: three times out of three, two of them alone; and with `0e6b00f` in the group. Likely cause, **not proved**: the page draws itself again and closes the field, so a matter of speed, not of a wrong result.
- `mrp_workorder` (Enterprise), `test_shop_floor`, `b25a4ef`: failed in the group. Alone it fails once out of three here and once out of three with CPython, at the same step with the same message: the list of suggestions of a search does not open in the browser. By chance, then, not a fault of ours. It failed in the group with `0e6b00f` too.
- `sign` (Enterprise), to watch: 2,190 MB of addresses at most for a limit of 2,560 (CPython 779), in two short peaks; the group ends as with CPython. Cause not looked for. With `0e6b00f`: 1,978 MB.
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
