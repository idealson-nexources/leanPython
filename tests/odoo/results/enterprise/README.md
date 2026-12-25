# Odoo Enterprise 20.0

Enterprise is proprietary: only numbers, names of modules and of tests, durations, and differences told in our own words are kept here. The database is not registered with Odoo, and the servers have no network.

Community at `67190f3f`, the 25 applications of `../../apps-enterprise.txt`, 25 December 2026. LeanPython: `5c54401`.

## Creation of the database, with demo data

| | CPython 3.12.3 | CPython, a second time (control) | LeanPython |
| --- | --- | --- | --- |
| modules installed | 352 | 352 | 352 |
| errors in the log | 0 | 0 | 0 |
| time | 7 min 22 s (with other work beside) | 6 min 53 s | 24 min 20 s (3.5 times the control) |

| Against the first database | control | LeanPython |
| --- | --- | --- |
| tables (without the views), the same with the same columns | 1,326 of 1,326 | 1,326 of 1,326 |
| rows of the first database; the other has 6 more (planning) | 213,244 | 213,244 |
| rows equal, dates left aside | 202,242 | 201,910 |
| tables with a difference | 54 | 55 |

What differs is what changes at each creation, with CPython too: colours drawn at random, keys and tokens, durations up to now, contacts of the same rank whose order changes, and three slots of the planning (425 in the first database, 428 in the control and in ours: the hour of the creation; ours has the same rows as the control but for the tokens).

One table differs with ours only: the order of the two persons notified of two requests for leave. Odoo reads them by an SQL query without `ORDER BY`, so PostgreSQL is free to give either; that it is the cause here is likely, not proved.

## Answers of the server

2,275 questions put to the server, asked with a private script made from `../../web.py`: 727 views, 504 lists of records and 806 groups (every window of the menu), 12 Gantt charts and 5 cohorts, 22 accounting reports (screen, PDF, XLSX; their contents compared), 20 dashboards, 30 documents, 58 printed documents, 23 pages of the site, and a sale from the quotation to the posted invoice.

| Database made by | CPython | LeanPython | answers alike |
| --- | --- | --- | --- |
| CPython | 117 s | 338 s (2.9 times) | 2,271 of 2,275 |
| LeanPython | 116 s | 351 s (3.0 times) | 2,272 of 2,275 |

Left aside in the comparison: the time of the answer, durations counted up to now, identifiers drawn at random. No difference is a fault of ours:

- three pages of error, which both give, hold a traceback where ours underlines the iterator of a `for` and CPython 3.12.3 does not. CPython 3.12.16, which ours follows, does (`compiler_for` in its `compile.c`);
- on the first database, a meeting room is free with ours and taken with CPython: a booking ended at noon, between the two runs.

Both refuse the same requests with the same messages (the wrong password asked on purpose, some questions that the script puts badly, and five exports of accounting reports: three PDF that need the patched `wkhtmltopdf`, which this machine has not, and the PDF and XLSX of the journal report, which fail in SQL). No `MemoryError`, under Odoo's own limits.

## A real browser

Chromium: the login, the 41 applications of the home menu each opened with its first record, then what a user does: a customer and an order typed in, five accounting reports opened and unfolded, the Gantt chart of the planning and a new slot, documents, dashboards, a spreadsheet whose formula is computed, a ticket moved to another stage, a subscription, Studio opened and left. 58 steps, the list of the applications counted as one. The script is private.

| Interpreter, database made by | steps that succeed | seen as with CPython | time |
| --- | --- | --- | --- |
| CPython, CPython | 58 of 58 | | 260 s |
| LeanPython, CPython | 58 of 58 | 58 of 58 | 382 s |
| LeanPython, LeanPython | 58 of 58 | 57 of 58 | 384 s |

The step that differs opens the first subscription of a list sorted by the next invoice: three have the same date, and PostgreSQL gives them in another order from one database to the next; the control made by CPython has the order of ours. The only errors of the pages are resources from the Internet, which is cut. LeanPython was being built, and dependencies installed, beside these runs: the times are not a measure of speed.

## Groups of tests

`tests-groups.txt`: for each group, the version of LeanPython, the tests alike, durations and memory (read every 10 s), then the names of the tests that fail with CPython or differ.

To watch: `sign` reaches 2,190 MB of addresses for Odoo's limit of 2,560 (CPython: 779), in two short peaks around tours in the browser; it ends without an error. The cause is not known yet; the group is to be run again with the next version, with the number of threads and of objects at the peaks.
