#!/usr/bin/env python3
"""Install widely used packages of PyPI, use each one once, and compare with CPython.

    many.py OUT INTERPRETER CPYTHON [--jobs N] [--limit SECONDS] [--warnings FILTER] [NAME ...]

Run it with CPython 3.12 or later. CPYTHON: a CPython 3.12 that has pip, best in a virtual environment of its own: the same versions are
installed there. For each NAME (default: all of many.txt that OUT/results has not yet): a new virtual environment of INTERPRETER,
`pip install NAME`, the program of many.txt, then the same program with CPYTHON. A package is ok if the output and the exit status are the
same, addresses and paths left out. Results: OUT/results (name, state, version, last line of the error); logs: OUT/NAME/.
--warnings default: the programs run without `-W ignore`, and what they write to stderr is compared too; any other FILTER is given to `-W`.
It stops before the next package when less than 2.5 GB of disk are free."""
import argparse, concurrent.futures, os, re, shutil, signal, subprocess, sys, time

a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
for n in ("out", "interpreter", "cpython"): a.add_argument(n)
a.add_argument("names", nargs="*")
a.add_argument("--jobs", type=int, default=2)
a.add_argument("--limit", type=float, default=900)
a.add_argument("--warnings", default="ignore")
a = a.parse_args()
OUT, EXE = os.path.abspath(a.out), os.path.abspath(a.interpreter)
REF = os.path.join(os.path.abspath(os.path.dirname(a.cpython)), os.path.basename(a.cpython))  # not resolved: it may be the one of an environment
USES = {}
for x in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "many.txt")).read().split("### ")[1:]:
    n, text = x.split("\n", 1); USES[n.strip()] = text
WITH = {"soupsieve": ["beautifulsoup4"]}  # what cannot be imported alone, with CPython neither
ENV = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON"))} | {"PIP_DISABLE_PIP_VERSION_CHECK": "1", "PIP_NO_INPUT": "1"}

FILTER = [] if a.warnings == "default" else ["-W", a.warnings]


def run(cmd, limit, cwd):
    """Status, output, errors; the time limit also ends what the program started."""
    p = subprocess.Popen(cmd, cwd=cwd, env=ENV, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         errors="replace", start_new_session=True)
    try: out, err = p.communicate(timeout=limit); code = p.returncode
    except subprocess.TimeoutExpired: code = "time"
    try: os.killpg(p.pid, signal.SIGKILL)
    except ProcessLookupError: pass
    if code == "time": out, err = p.communicate()
    return code, out, err


def norm(s): return re.sub(r"0x[0-9a-f]+|/[^\s'\"]*", "@", s)
def warned(s): return "\n".join(re.sub(r"0x[0-9a-f]+|/[^\s'\"]*/(?=[^/\s'\"]+\.py)|/tmp/[^\s'\"]*", "@", l) for l in s.split("\n"))
def same(s): return re.sub(r"[-_.]+", "-", s).lower()
def last(s): return (s.strip().splitlines() or [""])[-1][:200]


def one(n):
    if shutil.disk_usage(os.path.dirname(OUT)).free < 2.5e9: return None
    d = f"{OUT}/{n}"; v = d + "/env"; t = time.time()
    shutil.rmtree(d, ignore_errors=True); os.makedirs(d)
    try:
        code, out, err = run([EXE, "-m", "venv", v], 300, d)
        if code: return n, "FAILED venv", "", last(err)
        code, out, err = run([v + "/bin/pip", "install", n] + WITH.get(n, []), a.limit, d)
        open(d + "/pip", "w").write(out + err)
        if code: return n, "FAILED pip", "", last(err)
        kind = "source" if "Building wheel for" in out else "native" if re.search(r"(x86_64|arm64|universal2|cp312|abi3)[^ ]*\.whl", out) else "pure"
        found = re.search(r"Successfully installed (.*)", out)
        version = next((w.rsplit("-", 1)[1] for w in (found[1] if found else "").split() if same(w.rsplit("-", 1)[0]) == same(n)), "")
        open(d + "/use.py", "w").write(USES[n])
        t1 = time.time()
        code, out, err = run([v + "/bin/python", *FILTER, "use.py"], a.limit, d)
        t2 = time.time()
        run([REF, "-m", "pip", "install", f"{n}=={version}" if version else n], a.limit, d)
        ref = run([REF, *FILTER, "use.py"], a.limit, d)
        for f, r in ("got", (code, out, err)), ("want", ref): open(f"{d}/{f}", "w").write(f"{r[1]}\n--\n{r[2]}\n{r[0]}")
    finally: shutil.rmtree(v, ignore_errors=True)
    state = "ok" if code == ref[0] == 0 and norm(out) == norm(ref[1]) and (a.warnings == "ignore" or warned(err) == warned(ref[2])) else "both fail" if code and ref[0] else "DIFFERENT" if code == 0 else f"FAILED {code}"
    return n, state, f"{version} {kind} pip {t1 - t:.0f} s, use {t2 - t1:.1f} s", "" if state == "ok" else last(err) or last(out)


os.makedirs(OUT, exist_ok=True); results = OUT + "/results"; bad = 0
done = {l.split("\t")[0] for l in open(results)} if os.path.exists(results) else set()
with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
    for r in pool.map(one, a.names or [n for n in USES if n not in done]):
        if r is None: bad = 1; print("less than 2.5 GB free: stopped", flush=True); continue
        with open(results, "a") as f: f.write("\t".join(r) + "\n")
        bad |= r[1] != "ok"; print(*r, flush=True)
sys.exit(bad)
