# Results of the measure of `ed43d48`

Measured on 24 December 2026 at `85c881c` (the code of `ed43d48`), sha256 of the program `086b7b287e3d0397d44b56432c6bab7d5c4d6fb36252901249d7b52ff2172a36` (after `strip -s`: `c6e1cc9918fd3b8bf3ab7fa48e622f807a2014e8df7b125f53f6801d62213c9f`), against CPython 3.12.3; 4 processors, 16 GB. Made by `tests/odoo/campaign.sh`; `docs/odoo.md` draws the conclusions.

| File | What |
| --- | --- |
| `apps.txt` | creation of the databases: errors and time |
| `db.txt` | `apps_cpy` against `apps_lp` |
| `db-control.txt` | `apps_cpy` against a second database made by CPython: what changes without our interpreter |
| `web-DATABASE-INTERPRETER.txt` | the 1,839 answers: time, and those that are errors (18, the same everywhere: rights, faults of Odoo) |
| `webcmp-DATABASE.txt` | the answers of both interpreters on the same database |
| `browser-INTERPRETER.txt`, `brcmp.txt` | the 40 steps in Chromium. The errors of eLearning are images of the demo data at `localhost:8069`, where nothing listens |
