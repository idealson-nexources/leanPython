#!/usr/bin/env python3
"""table.py RESULTS COMMIT > PACKAGES.md: the table of a run of many.py (its file `results`).
own-tests.txt, beside this file: name<TAB>how the package's own suite ended, or a remark, written by hand from what final.sh gives."""
import os, sys

results, commit = sys.argv[1:]; here = os.path.dirname(os.path.abspath(__file__))
names = [x.split("\n", 1)[0].strip() for x in open(here + "/many.txt").read().split("### ")[1:]]
own = dict(l.rstrip("\n").split("\t", 1) for l in open(here + "/own-tests.txt") if "\t" in l)
TOGETHER = {"soupsieve": "installed together with `beautifulsoup4`: it cannot be imported without it, with CPython neither"}  # WITH in many.py
got = {}
for l in open(results):
    n, state, what, *error = l.rstrip("\n").split("\t"); got[n] = state, what.split(), error[0] if error else ""
head = open(here + "/PACKAGES.md").read().split("\n| Package |")[0]
first = f"{sum(v[0] == 'ok' for n, v in got.items() if n in names)} of {len(names)} packages install and work with LeanPython (commit `{commit}`, "
if missing := [n for n in names if n not in got]: print(f"{len(missing)} without a result: {' '.join(missing)}", file=sys.stderr)
# the text above the table is that of the page, with the new numbers
print("\n".join(first + l.split("`, ", 1)[1] if " packages install and work with LeanPython (commit " in l else l for l in head.split("\n")))
print("| Package | Installs | Works | Its own tests |\n|---|---|---|---|")
for n in names:
    state, what, error = got.get(n, ("not run", [], "")); error = error.replace("|", "\\|")
    kind = {"pure": "Python only", "native": "native code", "source": "from source"}
    installs = "not run" if state == "not run" else f"no: {error}" if state in ("FAILED pip", "FAILED venv") else "yes" + (f", {what[0]}, {kind.get(what[1], what[1])}" if len(what) > 1 else "")
    works = "yes" + (f"; {TOGETHER[n]}" if n in TOGETHER else "") if state == "ok" else "" if installs[:2] == "no" else f"**no** ({state}): {error}"
    print(f"| {n} | {installs} | {works} | {own.get(n, '')} |")
