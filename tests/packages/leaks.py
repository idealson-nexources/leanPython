#!/usr/bin/env python3
"""leaks.py OUT INTERPRETER CPYTHON [NAME | NAME.OPERATION ...]: does an operation that is made again and again keep memory? The operations are in leaks.txt.

Each operation has a process of its own: 2 seconds first, then 4 parts of as many turns, the memory (VmRSS) read after each, after gc.collect(). One that grew
by more than 200 KB is measured again, with 20 parts of 3 seconds: many only take a while to reach their level. LEAK: it still grows in the last three quarters, each of them, and by 5 bytes a turn
or more in the second half; CPython then does the same. OUT/table: NAME, operation, turns, bytes lost by a turn here (second half), with CPython, objects that gc sees more.
Packages: one environment for each interpreter in OUT, made at the first run. `+pg`: with a PostgreSQL server (suites/psycopg2.sh). JOBS (default 3) at once.
KEEP=1: all that the calls of the last 1000 turns gave is held. Without it, an operation takes the same addresses again and again, which hides what is kept by address."""
import ast, concurrent.futures as cf, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PIP = "cffi greenlet gevent lxml pillow cryptography numpy pandas psycopg2-binary sqlalchemy msgpack pyyaml aiohttp uvloop protobuf grpcio pyzmq regex ujson orjson lz4 zstandard brotli bcrypt markupsafe python-ldap".split()
HELP = r'''
import asyncio, gc, json, os, sys, time
HOST = os.environ.get("PSYCOPG2_TESTDB_HOST", ""); DSN = f"host={HOST} user=test dbname=psycopg2_test"
def attempt(f, log=None):
    try: return f()
    except Exception as e: str(e); log and log("x")
    else: raise SystemExit("no exception")
async def ret(x): return x
async def ret2(f): return f()
async def fetch(s, u):
    async with s.get(u) as r: return await r.json()
async def agather(n): return await asyncio.gather(*[asyncio.sleep(0) for _ in range(n)])
async def aqueue(): q = asyncio.Queue(); await q.put(1); return await q.get()
async def acancel():
    t = asyncio.ensure_future(asyncio.sleep(9)); await asyncio.sleep(0); t.cancel()
    try: await t
    except asyncio.CancelledError: pass
def rows(c):
    import sqlite3
    k = c.cursor(); k.row_factory = sqlite3.Row; return k.execute("select * from t").fetchall()
def tls():
    import ssl
    s = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER); s.load_cert_chain(os.environ["LEAK_CERT"]); c = ssl.SSLContext(ssl.PROTOCOL_TLS_CLIENT); c.check_hostname = False; c.verify_mode = ssl.CERT_NONE; return s, c
def handshake(ssl, s, c):
    a, b = ssl.MemoryBIO(), ssl.MemoryBIO(); x, y = s.wrap_bio(a, b, server_side=True), c.wrap_bio(b, a); left = [x, y]
    for _ in range(9):
        for o in list(left):
            try: o.do_handshake(); left.remove(o)
            except ssl.SSLWantReadError: pass
    assert not left; y.write(b"abc"); assert x.read() == b"abc"
def with_context(d):
    with d.localcontext() as c: c.prec = 5; return d.Decimal(1) / 3
def azip(z, io):
    b = io.BytesIO()
    with z.ZipFile(b, "w") as f: f.writestr("a", "b")
    return z.ZipFile(b).read("a")
class Obj: pass
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
'''
WORK = r'''
def turns(n):
    for _ in range(n): work()
if os.environ.get("KEEP"):  # what each call of the operation gave, for the last turns: at most 1000, 150 MB, or what is done in 2 seconds
    import collections
    def _k(x): Keep.now.append(x); return x
    class Keep: held = collections.deque(maxlen=1000); now = []
    def turns(n):
        for _ in range(n): Keep.now = []; work(); Keep.held.append(Keep.now)
    def begin():
        turns(3); m, t, n = rss(), time.monotonic(), 0
        while n < 1000 and time.monotonic() - t < 2 and rss() - m < 150000: turns(10); n += 10
        Keep.held = collections.deque(Keep.held, maxlen=n)
    begin()
def main(part, parts):
    t, n = time.monotonic(), 0
    while n < 20 or time.monotonic() - t < 2: turns(5); n += 5
    n = max(20, int(n / (time.monotonic() - t) * part)); gc.collect(); m = [rss()]; k = len(gc.get_objects())
    for _ in range(parts): turns(n); gc.collect(); m.append(rss())
    print(json.dumps([n * parts, m, len(gc.get_objects()) - k]), flush=True)
main(float(sys.argv[1]), int(sys.argv[2])); os._exit(0)
'''


def read():
    for x in open(HERE + "/leaks.txt").read().split("### ")[1:]:
        head, *lines = x.strip().split("\n"); setup = []
        for i, l in enumerate(lines):
            if m := re.match(r"([A-Za-z_0-9][\w ]*): (.+)", l): yield head.split()[0], "+pg" in head, "\n".join(setup), m[1], m[2]
            else: setup.append(l)


class Kept(ast.NodeTransformer):
    def generic_visit(self, n):
        super().generic_visit(n)
        return ast.Call(ast.Name("_k", ast.Load()), [n], []) if isinstance(n, (ast.Call, ast.Dict, ast.ListComp, ast.DictComp, ast.SetComp, ast.Await, ast.BinOp)) or isinstance(n, (ast.List, ast.Tuple)) and isinstance(n.ctx, ast.Load) else n
def kept(code): return "; ".join(ast.unparse(ast.fix_missing_locations(Kept().visit(x))) for x in ast.parse(code).body) if not re.match(r"(with|for|if|try|while|async|def) ", code) else ast.unparse(ast.fix_missing_locations(Kept().visit(ast.parse(code)))).replace(":\n    ", ": ")


def measure(which, job, part, parts=4):
    name, pg, setup, op, code = job; src = OUT + "/src/" + re.sub(r"\W", "_", f"{name}.{op}") + ".py"
    if os.environ.get("KEEP"): code = kept(code)
    open(src, "w").write(f"{HELP}\n{setup}\ndef work(): {code}\n{WORK}")
    c = [f"{OUT}/env-{which}/bin/python", "-P", "-W", "ignore", src, str(part), str(parts)]
    if pg: c = [HERE + "/suites/psycopg2.sh"] + c
    env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON"))} | {"LEAK_CERT": OUT + "/cert.pem"}
    p = subprocess.Popen(c, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, start_new_session=True)
    try: out, err = p.communicate(timeout=60 + 3 * part * parts)
    except subprocess.TimeoutExpired: os.killpg(p.pid, 9); p.communicate(); return "too slow"
    try: return json.loads(out.strip().split("\n")[-1])
    except ValueError: return f"FAILED {p.returncode}: {(err.strip().splitlines() or [''])[-1][:150]}"


def grew(r): return r[1][-1] - r[1][0] > 200
def leaks(r): m = r[1]; return m[5] < m[10] < m[15] < m[20] and lost(r) >= 5
def lost(r): m = r[1]; k = len(m) // 2; return round((m[-1] - m[k]) * 1024 / (r[0] / (len(m) - 1) * (len(m) - 1 - k)), 1)  # in the second half


def one(job):
    r = measure("ours", job, 2.5)
    if isinstance(r, str): return job, r, c if isinstance(c := measure("cpython", job, .5), str) else "works"
    if not grew(r): return job, r, None
    r = measure("ours", job, 3, 20)
    return job, r, measure("cpython", job, 1, 20) if isinstance(r, str) or leaks(r) else None


if __name__ == "__main__":
    OUT, ours, cpython, *names = sys.argv[1:]; OUT = os.path.abspath(OUT); os.makedirs(OUT + "/src", exist_ok=True)
    for w, e in ("ours", ours), ("cpython", cpython):
        if not os.path.exists(f"{OUT}/env-{w}/ok"):
            subprocess.run([os.path.abspath(e), "-m", "venv", f"{OUT}/env-{w}"], check=True); subprocess.run([f"{OUT}/env-{w}/bin/python", "-m", "pip", "install", "-q", *PIP], check=True); open(f"{OUT}/env-{w}/ok", "w")
    if not os.path.exists(OUT + "/cert.pem"):
        subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes", "-subj", "/CN=a", "-keyout", OUT + "/k.pem", "-out", OUT + "/c.pem"], check=True, stderr=subprocess.DEVNULL)
        open(OUT + "/cert.pem", "w").write(open(OUT + "/k.pem").read() + open(OUT + "/c.pem").read())
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", 3))) as pool, open(OUT + "/table", "a") as table:
        for job, r, c in pool.map(one, [j for j in read() if not names or j[0] in names or f"{j[0]}.{j[3]}" in names]):
            if isinstance(r, str): line = f"{r} | CPython: {c}"
            else: line = f"{r[0]} turns, {lost(r)} bytes" + (f", levels {r[1][0]} to {r[1][-1]} KB" if len(r[1]) > 5 and c is None else "") + (f" LEAK, CPython {lost(c) if not isinstance(c, str) else c}, objects {r[2]:+}, KB {r[1]}" if c is not None else "")
            print(f"{job[0]} | {job[3]} | {line}", file=table, flush=True)
            if isinstance(r, str) or c is not None: print(job[0], "|", job[3], "|", line, flush=True)
