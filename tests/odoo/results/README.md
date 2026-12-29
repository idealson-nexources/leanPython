# Results of the measure of `ed43d48`

Measured on 24 December 2026 at `85c881c` (the code of `ed43d48`), sha256 of the program `086b7b287e3d0397d44b56432c6bab7d5c4d6fb36252901249d7b52ff2172a36` (after `strip -s`: `c6e1cc9918fd3b8bf3ab7fa48e622f807a2014e8df7b125f53f6801d62213c9f`), against CPython 3.12.3; 4 processors, 16 GB. Made by `tests/odoo/campaign.sh`; `docs/odoo.md` draws the conclusions.

The 24 groups of tests are done to the end, each with one version of ours. Not done, by choice (25 December 2026), to go on with Odoo Enterprise: the databases, the answers and the browser again with `lp4`; `base`, `web` and `test_mail` again with `lp4` (they are done with `lp`); the tuples of the bus against CPython; speed on the idle machine; a last check of everything with one version.

| File | What |
| --- | --- |
| `apps.txt` | creation of the databases: errors and time |
| `db.txt` | `apps_cpy` against `apps_lp` |
| `db-control.txt` | `apps_cpy` against a second database made by CPython: what changes without our interpreter |
| `web-DATABASE-INTERPRETER.txt` | the 1,839 answers: time, and those that are errors (18, the same everywhere: rights, faults of Odoo) |
| `webcmp-DATABASE.txt` | the answers of both interpreters on the same database |
| `browser-INTERPRETER.txt`, `brcmp.txt` | the 40 steps in Chromium. The errors of eLearning are images of the demo data at `localhost:8069`, where nothing listens |
| `tests.txt`, `tests-run.txt`, `tests/` | Odoo's own tests: the comparison, the runs, the state of each test. `lp` is `ed43d48`; `lp2` is `7234f46` (code `1a99570`; after `strip -s`: `9cb91b21c20daca10ad8d0e92996e199595341300177e2992b11b092011a087c`) |
| `tests-82c36f9.txt`, `evented-82c36f9.txt` | ten groups and the evented server once more, on 26 December: 4,992 of 4,994 tests alike |
| `drive-82c36f9.txt` | `../drive.sh` on the same database (`cpy`), four runs in turn of CPython 3.12.3, `e30da26` and `82c36f9`, the first to fill the caches: processor time, memory and addresses after each phase |
| `tests-b25a4ef.txt`, `evented-b25a4ef.txt`, `drive-b25a4ef.txt`, `enterprise/tests-b25a4ef.txt` | the last check, 26 December: the same for `b25a4ef`, and 12 groups of Enterprise (names, results and durations only) |
| `tests-0e6b00f.txt`, `evented-0e6b00f.txt`, `drive-0e6b00f.txt`, `enterprise/tests-0e6b00f.txt` | the same for the version of the end, `0e6b00f`, 28 and 29 December |
| `profile-46ead32.txt` | the server's time by function (`perf`): alone, with what the allocator does for it, and with all it calls |
| `packages.txt` | the versions that pip installed for CPython |
| `evented-INTERPRETER.txt` | the evented server. `lp`, the frozen version, stopped after 14,404 connections (`RecursionError`); its processes were then killed by hand, which gives the last three lines |
| `evented-probe-lp2.txt` | what the evented process holds after 15,000 messages, then after 5,000 connections |
| `tests/lp2/website.json.xz` | not complete: the interpreter crashed (segmentation fault) after 322 tests; `../gclimit.py` shows the cause |
| `evented-lp3-N.txt`, `evented-memory-lp3-N.txt` | `lp3` is `d8b80c6` (code `b13c388`; after `strip -s`: `71ee16b0a22e6bb036b78138a45fd904f8a233c9e05854882671f27cb3ca36c2`): 15,000 then 40,000 connections; the second file has a line every 20 s: time, connections, resident memory in MB |
| `website-memory-lp4-run1.txt` | `lp4` is `34b8a42` (code `ba0a921`; after `strip -s`: `e76311f4d71f8e784f2ffbdaa2e99041b5cc8bce10731ab829be0d9997344ad9`). `website` with it, a line every 20 s: time, tests started, addresses, resident memory (MB), threads. It reaches Odoo's limit of 2,560 MB, with `MemoryError` from the 41st minute. Measured until 07:05:37; then the probe disturbed the process, whose limit was lifted, and gdb killed it: the run is in no table |
| `website-memory-cpy.txt` | the same measure of the whole `website` with CPython, same columns |
| `website-memory-lp4ui.txt`, `website-memory-cpyui.txt` | the same columns every 3 s, for `TestSnippets` and `TestUi` alone (98 tests) |
| `census-lp4ui.txt` | what fills the memory of `lp4` at the end of these tests, after three `gc.collect()` (`tests/speed/census`) |
| `trace-lp4ui.txt` | from the same image of the memory, by `../trace.cpp`: blocks counted more often than they are referred to, and what holds `AssetsBundle`, `ScssStylesheetAsset`, `TestCursor`, `Environment`. `../cycle_c.py` is the small program for the first cause |
| `snippet-translation.txt` | the test of `website` that failed with `lp4`, alone, three times with each interpreter: it passes, close to its delay |
| `website-memory-cpyfree.txt`, `tests/cpyfree/` | "limit lifted": the whole of `website` with CPython and no limit of memory (458 tests, 0 failures, 1 skipped); time, tests started, addresses, resident memory and its peak (MB) |
| `tests/lp4ui/`, `tests/cpyui/` | `TestSnippets` and `TestUi` of `website` alone, with Odoo's limits: 98 tests, no failure with either |
| `tests-lp4free.txt`, `tests/lp4free/`, `website-memory-lp4free.txt` | the same with `lp4`, limit lifted: 454 of 456 tests alike; at most 1,667 MB resident. The two that fail are a matter of speed: a step that has 10 s waits for pages that the server renders for the first time. `test_snippet_translation` passes alone, three times out of three |
| `tests-24-groups.txt` | **the 24 groups against CPython: 9,775 of 9,778 tests alike.** Each group with one version of ours: `lp`, `lp2`, `lp3`, `lp4`, or `lp4free` (`lp4`, limit of memory lifted). The interpreter was corrected between them, so this is not one version that passes all. The three that differ: a known difference (`test_17_…` of `base`) and two delays (`website`); see `tests-alone.txt` |
| `tests/lp9/`, `website-memory-lp9.txt` | `website` once more, `c9c3b39`, **within Odoo's limits**: 456 of 456 tests alike, no `MemoryError`; at most 1,015 MB resident and 1,895 of addresses (`lp4`, limit lifted: 1,667 and 2,173). Columns: time, tests started, addresses, resident, most resident (MB), threads. At the end, after a collection, the same number of objects alive as with CPython: `AssetsBundle` 0, `ScssStylesheetAsset` 81, `TestCursor` 0, `Environment` 83. 15 threads at most. 3,270 s with other groups beside |
| `website_sale-memory-lp4.txt` | `website_sale` with `lp4` and Odoo's limits, columns as `website-memory-cpyfree.txt`: at most 1,232 MB resident |
| `gc-share.txt` | `../gcshare.py` (for `odoo-bin shell`): what a collection adds to a page rendered for the first time, on a small heap and on one of 1.3 GB. **It says more than a server pays**: the program asks for a collection before each rendering, which with ours brings the next one forward, and the shell's own dict holds the big heap, which ours reads whole each time. `gc-share2.txt` does neither |
| `tests-alone.txt` | two of these three run alone, three times each: `test_17_…` fails with `lp` and passes with `lp4`; `test_website_seo_notification` passes with CPython, and twice out of three with `lp4` |
| `gc-share2.txt` | `../gcshare2.py`, the measure to keep: on a heap of 1.3 GB one rendering out of ten holds a whole collection and takes 2 s more (5.9 s instead of 3.8), about 5 % of the ten; on a small heap nothing is seen. CPython takes 0.8 s |
