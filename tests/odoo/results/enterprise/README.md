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
