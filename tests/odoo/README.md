# Odoo on the interpreter

Odoo Community 20.0, unmodified, run by this interpreter and by CPython 3.12, and what they do compared. The results and the known differences are in `docs/odoo.md`.

Needed: Ubuntu 24.04 with node and playwright's Chromium, about 10 GB, and nothing else running: the tests that drive a browser give each step 10 seconds. From a clone of this repository, as root:

```sh
export ODOO=~/odoo WORK=~/odoo-work
tests/build.sh                                            # Lean and the interpreter; prints the hash of the program
tests/odoo/machine.sh                                     # packages, PostgreSQL 16 with a role `odoo`, Odoo's sources
tests/odoo/setup.sh python3.12 cpy                        # a virtual environment with all of requirements.txt, for each interpreter
tests/odoo/setup.sh $PWD/.lake/build/bin/leanPython lp
tests/odoo/campaign.sh                                    # everything below, one thing after another; many hours; summaries in $WORK/report
```

`ODOO` is the checkout, `WORK` the directory for everything that is made (`env.sh` gives the defaults). `campaign.sh STEP` does one step again (`apps db web browser tests evented`); `LP=NAME` compares another virtual environment than `lp` (another version of the interpreter), `ONLY="crm stock"` runs these groups of tests only; a group of tests that has its result is not run again.

`ENTERPRISE=DIRECTORY` puts the modules of Odoo Enterprise first (a private archive, which stays out of this repository, like any error, view or data that quotes it), and cuts the servers off from everything but this machine; use another `WORK` with it, `APPS=apps-enterprise.txt` and `GROUPS_FILE`. `apps-enterprise.txt` leaves out the applications that need a device or an outside service (carriers, marketplaces, `social`, `voip`, `whatsapp`, `iot`, `obox`, `databases`). PostgreSQL needs `pgvector`, which the user must be allowed to install (`trusted = true` in `vector.control`).

| Script | What it does |
| --- | --- |
| `apps.sh lp` | creates a database with the applications of `apps.txt` and their demo data |
| `dbcmp.py apps_cpy apps_lp` | compares two databases: tables, columns, numbers of rows, contents without dates (run it with a virtual environment's Python: it needs psycopg2) |
| `web.sh lp lp` | starts the server on a copy of the database and asks for all windows, views, records, groups, reports, pages of the site, then makes a sale from the quotation to the posted invoice |
| `webcmp.py $WORK/web-cpy $WORK/web-lp` | compares the answers; keys, clock and addresses are left out |
| `browser.sh lp lp` | the same server in Chromium: every application, a customer and an order typed in, the shop's cart (needs node with playwright) |
| `tests.py run lp lp [group…]` | Odoo's own tests, one new database per group of `groups.txt` |
| `tests.py compare cpy lp` | compares them test by test |
| `evented.sh lp lp` | the server with processes and its evented one (gevent): 20 websockets, 15,000 messages of the bus, 15,000 connections, each a greenlet |
| `drive.sh NAME lp` | for speed and memory: the server inside one process, the same requests in phases, with the time and memory of each (`drive.py` says which); `stacks.py` says which Python code takes the time |

`FROM=cpy` makes `web.sh` and `browser.sh` use the database made by the other interpreter; `EXTRA` adds options of Odoo. Odoo's unit tests of its JavaScript (`WebSuite`, `MobileWebSuite`) are left out: they ask Python for one page and run for 40 minutes in the browser.
