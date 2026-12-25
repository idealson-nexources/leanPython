#!/usr/bin/env python3
"""Odoo's own tests of some modules with an interpreter, each group in a new database with demo data.

  tests.py run NAME VENV [group...]     results in $WORK/out/NAME/GROUP.json and .log; a group that is done is not run again
  tests.py compare A B [group...]       what differs, test by test"""
import json, os, re, subprocess, sys, time
HERE = os.path.dirname(os.path.abspath(__file__)); HOME = os.path.expanduser("~"); ODOO = os.environ.get("ODOO", HOME + "/odoo"); WORK = os.environ.get("WORK", HOME + "/odoo-work")
GROUPS = {g.split(":")[0]: (g.split(":")[1] if ":" in g else g).split(",") for g in open(os.environ.get("GROUPS_FILE", HERE + "/groups.txt")).read().split()}
# Odoo's unit tests of its JavaScript: 40 minutes in Chrome, which ask Python for a page and nothing else; they fail with CPython too on a loaded machine
JS = ("web:WebSuite", "web:MobileWebSuite")
LINE = re.compile(r"^\d+-\d+-\d+ \d+:\d+:\d+,\d+ \d+ (\w+) \S+ ([\w.]+): (.*)$")

def parse(log):
    """State of each test, and errors that belong to no test."""
    tests, other, now = {}, [], None
    for l in open(log, errors="replace"):
        m = LINE.match(l)
        if not m: continue
        level, where, text = m.groups()
        if t := re.match(r"Starting (\S+) \.\.\.", text): now = f"{where.removeprefix('odoo.addons.')}:{t[1]}"; tests[now] = "ok"
        elif t := re.match(r"skipped (\S+) : (.*)", text): tests[f"{where.removeprefix('odoo.addons.')}:{t[1]}"] = "skip " + t[2]
        elif t := re.match(r"(FAIL|ERROR): (?:Subtest )?(\S+)", text):
            k = f"{where.removeprefix('odoo.addons.')}:{t[2]}"; tests[k] = t[1]
        elif level in ("ERROR", "CRITICAL") and "failed, " not in text and "test_fail" not in text: other.append(f"{level} {where} {now}: {text[:200]}")
    return tests, other

def run(name, venv, groups):
    out = f"{WORK}/out/{name}"; os.makedirs(out, exist_ok=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON"))} | {"PGPASSWORD": "odoo"}
    sql = lambda q: subprocess.run(["psql", "-h", "127.0.0.1", "-U", "odoo", "postgres", "-qc", q], env=env, capture_output=True)
    port = 8100 + (sum(name.encode()) % 40) * 10
    for g in groups or GROUPS:
        if os.path.exists(f"{out}/{g}.json"): continue
        mods = GROUPS[g]; db = f"t_{name}_{g}"; sql(f'drop database if exists "{db}"'); t = time.time(); log = f"{out}/{g}.log"
        with open(log, "w") as f:
            try: code = subprocess.run([venv + "/bin/python", HERE + "/probe.py" if os.environ.get("PROBE") else ODOO + "/odoo-bin", "server", "-c", WORK + "/odoo.conf", f"--data-dir={WORK}/data-t-{name}", "-d", db, "-i", ",".join(mods), "--with-demo",
                    "--test-tags", ",".join(["/" + m for m in mods] + ["-/" + j for j in JS]), "--stop-after-init", *os.environ.get("EXTRA", "").split(), f"--http-port={port}", f"--gevent-port={port + 1}"], stdout=f, stderr=f, stdin=subprocess.DEVNULL, env=env, timeout=float(os.environ.get("LIMIT", "7200"))).returncode
            except subprocess.TimeoutExpired: code = "time"
        tests, other = parse(log); s = round(time.time() - t)
        json.dump({"code": code, "seconds": s, "tests": tests, "other": other}, open(f"{out}/{g}.json", "w"), indent=1)
        sql(f'drop database if exists "{db}"'); n = lambda x: sum(v.startswith(x) for v in tests.values())
        print(f"{name} {g}: code {code}, {s} s, {len(tests)} tests, {n('FAIL')} fail, {n('ERROR')} error, {n('skip')} skipped, {len(other)} other errors", flush=True)

def compare(a, b, groups):
    tot = same = 0
    for g in groups or GROUPS:
        try: x, y = (json.load(open(f"{WORK}/out/{n}/{g}.json")) for n in (a, b))
        except FileNotFoundError: continue
        for r in (x, y): r["tests"] = {k: v for k, v in r["tests"].items() if not re.search(r":(Mobile)?WebSuite\.", k)}
        d = [(k, x["tests"].get(k, "absent"), y["tests"].get(k, "absent")) for k in sorted(x["tests"].keys() | y["tests"].keys()) if x["tests"].get(k) != y["tests"].get(k)]
        n = len(x["tests"].keys() | y["tests"].keys()); tot += n; same += n - len(d)
        print(f"{g}: {n} tests, {len(d)} differ; {x['seconds']} s, {y['seconds']} s ({y['seconds'] / max(1, x['seconds']):.1f} times)")
        for k, p, q in d[:40]: print(f"    {k}\n        {a}: {p[:110]}\n        {b}: {q[:110]}")
    print(f"{same} of {tot} tests alike")

if __name__ == "__main__":
    if sys.argv[1:2] == ["run"]: run(sys.argv[2], os.path.join(WORK, sys.argv[3]), sys.argv[4:])
    elif sys.argv[1:2] == ["compare"]: compare(sys.argv[2], sys.argv[3], sys.argv[4:])
    else: sys.exit(__doc__)
