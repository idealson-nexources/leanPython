#!/usr/bin/env python3
"""limit.py OUT INTERPRETER [NAME ...]: native packages that hold many Python objects, under RLIMIT_AS, while the program makes cycles.

Each case is a process of its own: NAME makes COUNT objects that only the package holds, then the limit is what is mapped plus MARGIN MB, then cycles are made for SECONDS (default 6).
MemoryError is allowed: it is counted, what the turn made is dropped, and the program goes on. At the end what is held must be what it was. A signal, a panic, another exception or a wrong value is BAD;
mem: the program was ended by a MemoryError outside of its `try`, or by libpq's own "out of memory".
One line for each case: status, name, count, margin, turns, MemoryErrors, MB mapped above the start at the end. psycopg2 needs PSYCOPG2_TESTDB_HOST (suites/psycopg2.sh). JOBS (default 3)."""
import concurrent.futures as cf, os, subprocess, sys

CASE = r'''
import gc, os, resource, sys, time
name, count, margin, seconds = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4])
class Obj:
    def __init__(self, n): self.n = n
def numpy():
    import numpy as np
    a = np.empty(count, dtype=object)
    for i in range(count): a[i] = Obj(i)
    def turn():
        b = np.empty(50, dtype=object); b[:] = a[:50]; o = Obj(b); o.me = [o, b.copy()]; return o  # not through the array: numpy has no tp_traverse, with CPython it is lost too
    return turn, lambda: sum(x.n for x in a)
def pandas():
    import pandas as pd
    s = pd.Series([Obj(i) for i in range(count)], dtype=object); d = pd.DataFrame({"a": s, "b": range(count)})
    def turn():
        t = d.iloc[:40].copy(); o = Obj(t); o.me = [o, t["a"]]; return o
    return turn, lambda: sum(x.n for x in d["a"])
def lxml():
    from lxml import etree
    class E(etree.ElementBase): pass
    p = etree.XMLParser(); p.set_element_class_lookup(etree.ElementDefaultClassLookup(element=E)); r = p.makeelement("r"); held = []
    for i in range(count): e = etree.SubElement(r, "a", n=str(i)); held.append(e)
    def turn():
        x = etree.fromstring("<a><b>c</b><d e='f'/></a>", p); o = Obj(x); o.me = o; o.l = [y for y in x.iter()]; o.l.append(o.l); return o
    return turn, lambda: sum(int(e.get("n")) for e in held)
def pillow():
    from PIL import Image
    held = [Image.new("L", (2, 2), i % 251) for i in range(count)]
    for i, m in enumerate(held): m.info["o"] = Obj(i)
    def turn():
        m = Image.new("RGB", (40, 40)); m.info["me"] = m; o = Obj(m); o.r = m.resize((20, 20)); o.r.info["o"] = o; return o
    return turn, lambda: sum(m.info["o"].n for m in held)
def psycopg2():
    import psycopg2, psycopg2.extras
    c = psycopg2.connect(host=os.environ["PSYCOPG2_TESTDB_HOST"], user="test", dbname="psycopg2_test"); k = c.cursor()
    k.execute("select g, g::text, now() from generate_series(0, %s) g", (count - 1,)); rows = k.fetchall(); held = [psycopg2.extras.Json(Obj(r[0])) for r in rows]
    def turn():
        q = c.cursor(cursor_factory=psycopg2.extras.DictCursor); q.execute("select 1 a, 'b' b"); o = Obj(q.fetchone()); o.q = q; o.me = [o, psycopg2.extras.Json(o)]; return o
    return turn, lambda: sum(j.adapted.n + int(r[1]) - r[0] for j, r in zip(held, rows))
def mapped(): return int(open("/proc/self/statm").read().split()[0]) * resource.getpagesize()
turn, check = globals()[name](); want = count * (count - 1) // 2; assert check() == want
gc.collect(); start = mapped(); resource.setrlimit(resource.RLIMIT_AS, (start + margin * 2**20,) * 2)
end, turns, errors = time.monotonic() + seconds, 0, 0
while time.monotonic() < end:
    try:
        for _ in range(20):
            x = turn(); y = [Obj(None) for _ in range(20)]
            for p, q in zip(y, y[1:] + y[:1]): p.n = q; p.big = bytes(200)
            y[0].x = x; turns += 1
    except MemoryError: errors += 1; x = y = p = q = None
x = y = p = q = None; resource.setrlimit(resource.RLIMIT_AS, (start + margin * 2**20,) * 2)
try: gc.collect(); got = check()
except MemoryError: gc.collect(); got = check(); errors += 1
print(turns, errors, (mapped() - start) >> 20, "ok" if got == want else f"WRONG {got}, not {want}", flush=True)
'''
NAMES = "numpy lxml pillow pandas psycopg2".split()

def one(py, name, count, margin):
    try: r = subprocess.run([py, "-W", "ignore", "-c", CASE, name, str(count), str(margin), os.environ.get("SECONDS_", "6")], capture_output=True, text=True, timeout=600, errors="replace")
    except subprocess.TimeoutExpired: return f"BAD {name} {count} {margin} | no end after 600 s"
    out = r.stdout.strip()
    good = r.returncode == 0 and out.endswith(" ok")
    if good: t, e, m, _ = out.split(); return f"ok  {name} {count} {margin} | {t} turns, {e} MemoryError, {m} MB"
    last = (r.stderr.strip().splitlines() or [""])[-1]
    if r.returncode == 1 and "WRONG" not in out and (last.startswith("MemoryError") or "memory" in last and last.startswith("psycopg2.")): return f"mem {name} {count} {margin} | ended by {last[:150]}"
    return f"BAD {name} {count} {margin} | status {r.returncode} | {out[-200:]} | " + " / ".join((r.stderr.strip().splitlines() or [""])[-6:])[-900:]

def main():
    out, base, names = sys.argv[1], sys.argv[2], sys.argv[3:] or NAMES
    env = os.path.join(out, "env"); py = env + "/bin/python"
    if not os.path.exists(py):
        subprocess.run([base, "-m", "venv", env], check=True); subprocess.run([py, "-m", "pip", "install", "-q", "numpy", "pandas", "lxml", "pillow", "psycopg2-binary"], check=True)
    cases = [(n, c, m) for n in names for c in (20000, 100000, 300000) for m in (20, 50, 100, 300)]; bad = 0
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", "3"))) as pool:
        for line in pool.map(lambda c: one(py, *c), cases): print(line, flush=True); bad += line.startswith("BAD")
    print(len(cases) - bad, "of", len(cases)); sys.exit(bad > 0)
main()
