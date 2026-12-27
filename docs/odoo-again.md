# To do the comparison with Odoo again, on this machine or a new one

State of 26 December 2026. The last check is to come once `is` compares addresses. What each script does is in [tests/odoo/README.md](../tests/odoo/README.md), the results in [odoo.md](odoo.md). Of Odoo Enterprise, only steps
and numbers stand here: this repository is public, that code is not.

## What there is, and what is lost with the machine

| | Where | Size | To have it again |
| --- | --- | --- | --- |
| Odoo Community 20.0, commit `67190f3f59c611925947311a5c806b48091de9bd` | `~/odoo` | 1.6 GB | `machine.sh` |
| Virtual environments, files of the databases, results | `~/odoo-work` | 7.6 GB | `setup.sh`, `campaign.sh` |
| Databases `apps_cpy`, `apps_lp`: 34 applications, 236 modules, demo data | PostgreSQL 16 | 148 MB each | `apps.sh`; durations in `tests/odoo/results/apps.txt` |
| Archive of Enterprise, 122,018,173 bytes, SHA-256 `874f560a8eb6ed2e52343be8f7e290464925218ed00c30e7bf6bae512ddca80d` | `~/odoo-enterprise-dl` | 117 MB | **only the owner can give it again** |
| The same, unpacked | `~/odoo-enterprise/enterprise` | 950 MB | from the archive |
| Databases `apps_ent_cpy`, `apps_ent_lp`: 25 applications, 352 modules, demo data | PostgreSQL 16 | 174 and 170 MB | `apps.sh`: 7 min with CPython, 24 with ours |
| Results of Enterprise | `~/ent-work` | 5.9 GB | the steps below |
| Results of CPython for the 24 groups of Community | also in `tests/odoo/results/tests/cpy` | | `xz -d` into `$WORK/out/cpy`; 2.2 hours otherwise |

## Community

Ubuntu 24.04, 4 processors, 15 GB of memory, 20 GB free, node with playwright's Chromium, and nothing else running. As root, from a clone:

```sh
export ODOO=~/odoo WORK=~/odoo-work
tests/build.sh
tests/odoo/machine.sh
tests/odoo/setup.sh python3.12 cpy                             # the system's CPython was 3.12.3
tests/odoo/setup.sh $PWD/.lake/build/bin/leanPython lp
tests/odoo/campaign.sh                                         # or: campaign.sh apps db web browser tests evented
```

The versions that pip chose are in `tests/odoo/results/packages.txt`: some are left open by Odoo, so compare them with `pip freeze` before a difference is looked for elsewhere.

For another version of the interpreter on a machine that has all this: copy the program to a place of its own, since a build replaces it (`~/NAME/bin/leanPython`), then `setup.sh ~/NAME/bin/leanPython NAME` and `LP=NAME campaign.sh`.
Two groups that have shown faults are worth being first: `website` (memory and delays) and `base`.

What to expect: `test_17…` of `base` differs; `test_cloc_user_space` of `web` and `test_shop_floor` of `mrp_workorder` (Enterprise) fail by chance on both sides; `test_knowledge_article_commands_tour` of `knowledge` (Enterprise) differs; everything else as with CPython.
A test that fails is run again alone, three times on each side, before it is called a difference.

## Enterprise

1. Ask the owner for the archive, check its SHA-256, unpack it **outside any clone** (908 entries in `enterprise`).
2. `apt-get install postgresql-16-pgvector` (it was 0.6.0), and `trusted = true` in `/usr/share/postgresql/16/extension/vector.control`.
3. `export ENTERPRISE=~/odoo-enterprise/enterprise WORK=~/ent-work APPS=apps-enterprise.txt GROUPS_FILE=$PWD/tests/odoo/groups-enterprise.txt`: other databases and results than Community's. `env.sh` then lets the servers reach this machine only. The
   database is never registered with Odoo.
4. Databases, answers of the server, Chromium, then the 21 groups of tests: the same scripts. The 21 groups took 2.1 hours with CPython, two to three times that with ours.
5. The scripts that ask for the screens of Enterprise (`web.py`, `browser.js` and small tools, 14 files) are in `~/ent-work/scripts` and not in this repository. If they are lost, they have to be written again from those of
   `tests/odoo`: 2,275 requests (views, lists, groups, Gantt charts, cohorts, 22 accounting reports, dashboards, documents, printed reports, pages of the site, a sale up to its invoice) and 58 steps in Chromium.
6. Into the repository go numbers, names of modules and tests, durations, and differences in our own words. Errors, views, pictures and contents do not. `git diff --cached` is read before each commit.

What to expect: `test_knowledge_article_commands_tour` of `knowledge` failed with ours only; 37 tests fail on both sides.

## Own tests of the native packages

For changes of the C API, beside `tests/capi/run.sh` (with and without `LEANPYTHON_GCCHECK=1`) and `tests/freed.py`: sources of `lxml` 6.2.1, `psycopg2` 2.9.13 and `uvloop` 0.24.0 from PyPI, `gevent` 26.9.0 and `greenlet` 3.5.6 installed. The commands are those of
`tests/packages/final.sh` and `tests/packages/repeat-suites.txt`. On a machine without IPv6, `has_IPv6` of `uvloop/_testbase.py` is set to `False` for both interpreters; `test_tcp` of uvloop needs `pyOpenSSL`.
With `psycopg2-binary`, `test_pgconn_ptr` fails with CPython too.
