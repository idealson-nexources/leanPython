# C123: the interpreter's side

Campaign C123 compares CPython (C), this interpreter (P) and formal-odoo's Lean model (M) on the same programs. formal-odoo owns the corpus, M and the verdicts;
here are the candidates, how they are run, and what they gave. A result is that of one candidate on one system, no more.

| File | Role |
| --- | --- |
| `run.sh` | one program in a clean environment; how it ended, its last line, the hash of the interpreter |
| `pilot.sh`, `collect.py` | the common corpus, alone and in a real Odoo shell; its records as `P.jsonl` |
| `witness.sh` | one of formal-odoo's programs in a real Odoo shell |
| `native.py`, `local/` | packages with native code, one operation each; how a program ends; Odoo's imports |
| `runtime.py` | `runtime.json` of a candidate |

## Candidates (macOS, ARM64)

| Name | Commit | What it is |
| --- | --- | --- |
| P0 | `f069eec` | the port, wholly tested on a Mac; Odoo's server does not start outside a virtual environment |
| P1 | `07244e1` | `main` of 25 December; the same fault |
| P2 | `a32c946` | P1, and `site` is loaded before every program (`tests/conformance/site_loaded.py`) |
| P3 | `db6b74b` | P2, and the address in a `repr` is `hex(id(x))` (`tests/conformance/address_text.py`) |

P3: the six cases of corpus v1 (`c16e8cdc…`) in Odoo Community `530bc278` with PostgreSQL 16, twice, and the ten programs of V4, twice, print what CPython 3.12.16 prints.
Not done: Linux x86-64; a second snapshot made apart.
