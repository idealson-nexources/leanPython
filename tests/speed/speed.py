"""The measure of speed: LeanPython against CPython 3.12, and the text of README's section "Performance". What it needs: README.md, beside this file.

  speed.py BIN [step…]                   measure what has no result yet for this binary; without steps, all those that have what they need, then the report
  speed.py BIN report                    write the report again
  speed.py BIN readme                    put the report between the marks `<!-- speed.py … -->` of README ($README, by default that of the repository)

In the environment: CPYTHON (python3.12); SPEED_DIR (.lake/speed); LEANSPEC (references/leanSpec); COMMIT, the version that the report names, by default
the last commit; AGAIN=1, measure a step again; FORCE=1, do not wait for a calm machine; QUICK=1, few rounds (a rehearsal).

Steps, in this order. Instructions (valgrind) do not depend on the load: they come first and use three cores. The others are in real time, one program at
a time, ours and CPython's by turns, and wait for a load below 0.7 before each round.
  instr   the 64 programs of programs.py    gen     generators and coroutines, instructions a value
  start   an empty program, and one that imports asyncio     time64  the 64 programs in processor time, the best of five
  venv    python -m venv, pip install --no-binary, again     pass    PBKDF2 and scrypt
  alloc   the three programs of the allocator                misc    collection, numpy, instances of a C subclass, a second interpreter
  spec    leanSpec: xmss/test_interface.py with our replacements (ours only), with the real packages less numba, with numba; the tests of its types
A way of running leanSpec that fails is told in the report, and does not stop the measure.
Results, in SPEED_DIR/out: speed-<hash of BIN>.json (one entry a step, with the load before and after), speed.md (README's section), speed-table.md
(each program).
"""
import collections, concurrent.futures as cf, hashlib, json, os, pathlib, re, resource, statistics as st, subprocess, sys, tempfile, time
from count import DIR, ENV, HERE, PROGRAMS, REPO, TMP, binary, collected, geo, programs

if len(sys.argv) < 2: sys.exit(__doc__)
BIN, CPY = binary(sys.argv[1]), binary(os.environ.get("CPYTHON", "python3.12"))
VER, OPTIONS = subprocess.run([CPY, "-c", "import platform, sysconfig; print(platform.python_version(), sysconfig.get_config_var('CONFIG_ARGS'), sep='\\n')"],
    capture_output=True, text=True, check=True, env=ENV).stdout.strip().split("\n")
if not VER.startswith("3.12."): sys.exit(f"{CPY} is Python {VER}, not 3.12")
OPTIONS = [o for o in ("--enable-optimizations", "--with-lto", "--enable-bolt") if o in OPTIONS]
# packages of PyPI, installed as README.md says; leanSpec's, once by ours and once by CPython; the specification itself
SITES, SPEC, LEANSPEC = DIR / "sites", {"ours": DIR / "leanspec/ours", "cpy": DIR / "leanspec/cpython"}, pathlib.Path(os.environ.get("LEANSPEC", REPO / "references/leanSpec")).absolute()
NEEDS = {"misc": [SITES / "numpy/numpy", SITES / "greenlet/greenlet"], "spec": [LEANSPEC / "src", *(d / "numba" for d in SPEC.values())]}
QUICK, FORCE, AGAIN = (bool(os.environ.get(k)) for k in ("QUICK", "FORCE", "AGAIN"))
KEY = hashlib.sha256(open(BIN, "rb").read()).hexdigest()[:12]
OUT = DIR / "out"; OUT.mkdir(exist_ok=True)
FILE = OUT / f"speed-{KEY}{'-quick' if QUICK else ''}.json"
R = json.loads(FILE.read_text()) if FILE.exists() else {}
NAMES = {"ours": BIN, "cpy": CPY}


def calm():
    if FORCE: return
    t = time.time()
    while os.getloadavg()[0] >= 0.7:
        if time.time() - t > 900: sys.exit(f"the machine is not calm: load {os.getloadavg()[0]:.1f}")
        time.sleep(5)


def run(*cmd, env=None, cwd=None):
    """processor time, real time, output"""
    a = resource.getrusage(resource.RUSAGE_CHILDREN); t = time.perf_counter()
    p = subprocess.run(cmd, env=ENV | (env or {}), cwd=cwd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    t = time.perf_counter() - t; b = resource.getrusage(resource.RUSAGE_CHILDREN)
    if p.returncode: raise SystemExit(f"{cmd}: {p.returncode}\n{p.stdout[-500:]}\n{p.stderr[-1500:]}")
    return b.ru_utime + b.ru_stime - a.ru_utime - a.ru_stime, t, p.stdout


def turns(n, jobs):
    """n rounds of {name: function that gives numbers}, one round in one order and the next in the other; the medians, least and greatest"""
    got = collections.defaultdict(list)
    for i in range(n):
        for k, f in (list(jobs.items()) if i % 2 else list(jobs.items())[::-1]): calm(); got[k].append(f())
    return {k: [[st.median(c), min(c), max(c)] for c in zip(*v)] for k, v in got.items()}


def instr():
    with cf.ThreadPoolExecutor(3) as ex:
        f = {k: ex.submit(programs, b) for k, b in NAMES.items()}
        r = {k: f[k].result() for k in f}
    assert r["ours"].keys() == r["cpy"].keys() and len(r["cpy"]) == 64, (len(r["ours"]), len(r["cpy"]))
    return r


GEN = {
    "a loop over a generator": ("def g(n):\n for i in range(n): yield i\ndef go(n):\n for x in g(n): pass", "go({n})"),
    "a generator that waits inside `with`": ("import contextlib\nclass C:\n def __enter__(s): return s\n def __exit__(s,*a): pass\ndef g(n):\n with C():\n  for i in range(n): yield i\ndef go(n):\n for x in g(n): pass", "go({n})"),
    "`send`": ("def g():\n x=0\n while 1: x=yield x\ndef go(n):\n q=g(); next(q); s=q.send\n for i in range(n): s(i)", "go({n})"),
    "`yield from`, three deep": ("def g(n,d):\n if d: yield from g(n,d-1)\n else:\n  for i in range(n): yield i\ndef go(n):\n for x in g(n,3): pass", "go({n})"),
    "a generator expression": ("def go(n): return sum(i for i in range(n))", "go({n})"),
    "making a generator and its first value": ("def g(): yield 1\ndef go(n):\n for i in range(n): next(g())", "go({n})"),
    "`await` of a coroutine": ("async def f(x): return x\nasync def m(n):\n for i in range(n): await f(i)\ndef go(n):\n try: m(n).send(None)\n except StopIteration: pass", "go({n})"),
}


def gen():
    n = 2000
    with cf.ThreadPoolExecutor(3) as ex:
        f = {t: {k: [ex.submit(collected, [b, "-S", "-c", s + "\n" + c.format(n=m)]) for m in (10, 10 + n)] for k, b in NAMES.items()} for t, (s, c) in GEN.items()}
        return {t: {k: (q.result() - p.result()) / n for k, (p, q) in d.items()} for t, d in f.items()}


PROGS = {"empty": "pass", "asyncio": "import asyncio, unittest, json"}


def start():
    r = {"instructions": {}}
    for p, c in PROGS.items():
        for b in NAMES.values(): run(b, "-c", c)
        r["instructions"][p] = {k: collected([b, "-c", c]) for k, b in NAMES.items()}
        r[p] = turns(5 if QUICK else 41, {k: lambda b=b: run(b, "-c", c)[:2] for k, b in NAMES.items()})
    return r


def time64():
    src = open(PROGRAMS).read(); a, b = src.index("def T("), src.index("import json,pickle")
    src = src[:a] + """def T(n,f,k=1):
    c=time.process_time; f(); k=1
    while True:
        gc.collect(); a=c()
        for _ in range(k): f()
        d=c()-a
        if d>=%s: break
        k=max(k+1,int(k*%s*1.2/max(d,1e-5)))
    b=d/k
    for _ in range(4):
        gc.collect(); a=c()
        for _ in range(k): f()
        b=min(b,(c()-a)/k)
    print(n,b,flush=True)
""" % (("0.004",) * 2 if QUICK else ("0.03",) * 2) + src[b:]
    best = {k: {} for k in NAMES}
    with tempfile.TemporaryDirectory(dir=TMP) as d:
        f = d + "/time64.py"; open(f, "w").write(src)
        for i in range(1 if QUICK else 2):
            for k, b in NAMES.items():
                calm()
                for l in run(b, f)[2].splitlines(): n, t = l.split(); best[k][n] = min(float(t), best[k].get(n, 9e9))
    return best


def venv():
    def one(b):
        with tempfile.TemporaryDirectory(dir=TMP) as d:
            c = d + "/cache"; os.mkdir(c)
            # what was downloaded is kept, not the wheels that were built
            if (h := pathlib.Path.home() / ".cache/pip/http-v2").exists(): os.symlink(h, c + "/http-v2")
            pip = [d + "/v/bin/python", "-m", "pip", "install", "--disable-pip-version-check", "--no-binary", ":all:"]; e = {"PIP_CACHE_DIR": c}
            return sum((run(*x, env=e)[:2] for x in ([b, "-m", "venv", d + "/v"], [*pip, "markupsafe"], [*pip, "--force-reinstall", "markupsafe"])), ())
    for b in NAMES.values(): one(b)
    return turns(1 if QUICK else 7, {k: lambda b=b: one(b) for k, b in NAMES.items()})


def inside(code, n, env=None):
    """real time in ms measured by the program itself, which prints one number a line"""
    return turns(n, {k: lambda b=b: [float(x) for x in run(b, "-c", code, env=env)[2].split()] for k, b in NAMES.items()})


def passwords():
    return inside("""import hashlib as h,time
def t(f):
    b=9e9
    for _ in range(3): a=time.perf_counter(); f(); b=min(b,time.perf_counter()-a)
    print(b*1000)
t(lambda: h.pbkdf2_hmac('sha256',b'secret',b'salt'*4,870000//10))
t(lambda: h.scrypt(b'secret',salt=b'salt'*4,n=16384,r=8,p=1,maxmem=1<<26))""", 1 if QUICK else 7)


def alloc():
    r = {"start": turns(1 if QUICK else 5, {k: lambda b=b: (0, 0, int(run(b, "-c", "print([l.split()[1] for l in open('/proc/self/status') if l.startswith('VmHWM')][0])")[2]) / 1024) for k, b in NAMES.items()})}
    for p in ("churn", "small", "threads"):
        def one(b, v):
            # the program reads its own peak: what wait4 gives would include this process, from before the exec
            f = f"{HERE}/shim/alloc/{p}.py"; code = f"exec(compile(open({f!r}).read(),{f!r},'exec'),{{'__name__':'__main__'}})\nprint([l.split()[1] for l in open('/proc/self/status') if l.startswith('VmHWM')][0])"
            c, t, o = run(b, "-c", code, env=v); return c, t, int(o.split()[-1]) / 1024
        # "slow mode": the setting of the allocator that Lean's programs have by default
        r[p] = turns(1 if QUICK else 9, {"ours": lambda: one(BIN, {}), "ours, slow mode": lambda: one(BIN, {"MIMALLOC_PAGE_FULL_RETAIN": "2"}), "cpy": lambda: one(CPY, {})})
    return r


def misc():
    n = 1 if QUICK else 5
    head = """import time
def t(f,k):
    b=9e9
    for _ in range(5):
        a=time.perf_counter()
        for _ in range(k): f()
        b=min(b,(time.perf_counter()-a)/k)
    print(b*1000)
"""
    r = {"collection with asyncio, unittest and json loaded: the first, one more (ms)": inside(head + "import gc\ngc.disable()\nimport asyncio,unittest,json\na=time.perf_counter(); gc.collect(); print((time.perf_counter()-a)*1000)\nt(gc.collect,5)", n)}
    r["numpy a + a: 3 elements, a million (ms)"] = inside(head + "import numpy as np\na=np.arange(3.); b=np.arange(1e6)\nt(lambda:a+a,2000)\nt(lambda:b+b,20)", n, {"PYTHONPATH": str(SITES / "numpy")})
    r["an instance of a Python subclass of a class in C, greenlet (ms)"] = inside(head + "import greenlet\nclass G(greenlet.greenlet): pass\nt(G,2000)", n, {"PYTHONPATH": str(SITES / "greenlet")})
    r["an interpreter made, that imports asyncio, and ended (ms)"] = inside(head + """import _xxsubinterpreters as x
def f(): i=x.create(); e=x.run_string(i,'import asyncio'); assert e is None,e; x.destroy(i)
t(f,1)""", n)
    return r


def spec():
    # nothing is written into the specification
    cwd = LEANSPEC; face = "tests/lean_spec/subspecs/xmss/test_interface.py"; types = "tests/lean_spec/types"
    code = "import sys, pytest; sys.path[1:1] = ['src', 'packages/testing/src']; sys.exit(pytest.main(['-q', *sys.argv[1:]]))"
    # less what leanSpec's settings add, coverage first; our replacement of pytest reads no settings and does not know these options
    plain = ["-p", "no:cacheprovider", "--no-header", "-o", "addopts=--strict-markers"]
    pyc = tempfile.TemporaryDirectory(dir=TMP)  # compiled files, warm after the first run of each interpreter
    less = ["-k", "activation_interval or boolean"] if QUICK else []
    def one(k, tests, env):
        calm()
        try: c, t, o = run(NAMES[k], "-c", code, *([] if "LEANPYTHON_REPLACEMENTS" in env else plain), tests, *less, env={"LEAN_ENV": "test", "PYTHONPYCACHEPREFIX": f"{pyc.name}/{k}"} | env, cwd=cwd)
        except SystemExit as e: return {"failed": str(e)[-1500:]}
        return {"cpu": c, "real": t, "last line": o.strip().splitlines()[-1]}
    def real(k, *first): return {"PYTHONPATH": ":".join([*first, str(SPEC[k]), f"{HERE}/shim/extra"])}
    ours = {"LEANPYTHON_REPLACEMENTS": "1"}; one("ours", types, ours)
    r = {"types, replacements": {"ours": [one("ours", types, ours)]}, "replacements": {"ours": [one("ours", face, ours)]}}
    for k in NAMES: one(k, types, real(k))
    r["no numba"] = {k: [one(k, face, real(k, f"{HERE}/shim/nonumba"))] for k in NAMES}
    for t in ("numba, first", "numba, again", "types"): r[t] = {k: [] for k in NAMES}
    for i in range(1 if QUICK else 3):
        for k in list(NAMES)[::1 if i % 2 else -1]:
            # what numba compiles is kept in a folder that starts empty
            with tempfile.TemporaryDirectory(dir=TMP) as d:
                e = real(k) | {"NUMBA_CACHE_DIR": d}
                for t, f in (("numba, first", face), ("numba, again", face), ("types", types)): r[t][k].append(one(k, f, e))
    pyc.cleanup()
    return r


STEPS = {"instr": instr, "gen": gen, "start": start, "time64": time64, "venv": venv, "pass": passwords, "alloc": alloc, "misc": misc, "spec": spec}
GROUPS = [
    ("Sorting, very large integers", "sort bigint str(bigint)"),
    ("Compiling and `exec`, creating classes, splitting, joining and replacing text, slices, large bytes and integers, named tuples", "compile exec ast.parse class split.join replace slice listdel int(str) bytes namedtuple"),
    ("`%` formatting, f-strings, `str.format`, `json.dumps`, base64, SHA-256, encodings, random numbers", "percent fstring format str+= json.dumps base64 sha256 encode random"),
    ("Sets, counters, dicts, `groupby`, `lru_cache`, sorting with a key, garbage collection", "set counter dictiter groupby lru sort.key gc.collect gc.small"),
    ("Reading text files, `csv`, `json.loads`, `datetime`, `struct`, `pickle`", "lines readlines open.iter csv json.loads datetime strftime struct pickle.loads pickle.dumps"),
    ("Modules in pure Python: `ast`, `tokenize`, `inspect`, `dataclasses`, `enum`, `difflib`, `copy`, `json` with `indent`, `pickle`", "ast.dump ast.unparse ast.walk tokenize inspect dataclass enum difflib deepcopy json.indent pickle._dumps pickle._loads"),
    ("Small loops in Python: matrices, queens, `shuffle`, `heapq`", "matmul nqueens shuffle heapq"),
    ("Regular expressions, `textwrap`", "re.sub re.findall re.compile textwrap"),
    ("`itertools.chain` and `product`", "chain product"),
    ("`decimal`", "decimal"),
]


def report():
    def num(x): return f"{x:.0f}" if x >= 20 else f"{x:.1f}" if x >= 1 else f"{x:.2f}"
    def pair(d, i): return f"{num(d['ours'][i][0])} against {num(d['cpy'][i][0])}"
    out = []; ins = R["instr"]["result"]; ratio = {k: ins["ours"][k] / ins["cpy"][k] for k in ins["cpy"]}
    named = [n for _, g in GROUPS for n in g.split()]; assert sorted(named) == sorted(ratio), set(named) ^ set(ratio)
    commit = os.environ.get("COMMIT") or subprocess.run(["git", "-C", str(REPO), "log", "-1", "--format=%h"], capture_output=True, text=True).stdout.strip()
    t = R.get("time64", {}).get("result"); tr = t and {k: t["ours"][k] / t["cpy"][k] for k in t["cpy"]}
    line = "LeanPython is slower than CPython. " + (f"It takes **{geo(tr.values()):.1f} times** the processor time, and {geo(ratio.values()):.2f} times the instructions, which hardly depend on the machine's load" if t else f"It takes {geo(ratio.values()):.2f} times the instructions")
    out += [line + f": geometric means over 64 programs, version `{commit}`. The CPython of all these comparisons is {VER}, " + (f"built with `{' '.join(OPTIONS)}`" if OPTIONS else "built without the options that make it fast") + ". " + ("Nothing else ran on the machine. " if not FORCE else "") + "Instructions serve to follow the progress: 3.34 on `4af8d7a`, 2.94 on `0473b62`, 2.88 on `334b1d7`, all on 23 December, 2.85 on `f033321`. Each program starts just after a full garbage collection, which is not counted, in both interpreters: the collections counted are those that its own allocations cause. By kind of program, against CPython (mean, then the least and the greatest):", ""]
    out += ["| Kind of program | Time | Instructions |", "| --- | --- | --- |"]
    def cell(d, g): x = [d[n] for n in g]; return num(geo(x)) + (f" ({num(min(x))} to {num(max(x))})" if len(x) > 1 else "")
    for title, g in sorted(GROUPS, key=lambda g: geo([(tr or ratio)[n] for n in g[1].split()])):
        g = g.split(); out.append(f"| {title} | {cell(tr, g) if t else ''} | {cell(ratio, g)} |")
    if "gen" in R:
        x = [v["ours"] / v["cpy"] for v in R["gen"]["result"].values()]; out.append(f"| Generators and coroutines, for each value ({len(x)} programs that are not among the 64) | | {num(geo(x))} ({num(min(x))} to {num(max(x))}) |")
    def both(d, i, u, k=1): a, b = d["ours"][i][0] * k, d["cpy"][i][0] * k; return f"{num(a / b)}: {num(a)} {u} against {num(b)}"
    if "misc" in R:
        gc_, numpy, inst, interp = R["misc"]["result"].values()
        out.append(f"| The first garbage collection with `asyncio`, `unittest` and `json` loaded | {both(gc_, 0, 'ms')} | |")
        out.append(f"| One more collection when nothing has changed | {both(gc_, 1, 'ms')} | |")
        out.append(f"| A second interpreter that imports `asyncio`, made and ended | {both(interp, 0, 'ms')} | |")
        out.append(f"| Calls between Python and C: `a + a` with two small numpy arrays | {both(numpy, 0, 'µs', 1000)} | |")
        out.append(f"| An instance of a Python class based on a class in C (`greenlet`) | {both(inst, 0, 'µs', 1000)} | |")
        out.append(f"| `a + a` with a million elements, where the work is in C | {both(numpy, 1, 'ms')} | |")
    if "alloc" in R:
        v = R["alloc"]["result"]; out += ["", "| Memory at most | Against CPython |", "| --- | --- |"]
        for p, title in (*((("start", "An empty program"),) if "start" in v else ()), ("small", "Small objects: trees, tuples, numbers, a dict"), ("churn", "Objects of many sizes, made and dropped in disorder"), ("threads", "Objects of several threads")): out.append(f"| {title} | {both(v[p], 2, 'MB')} |")
    out.append("")
    if "start" in R:
        s = R["start"]["result"]; i = s["instructions"]
        out.append(f"- **Start**: {s['empty']['ours'][1][0]*1000:.0f} ms against {s['empty']['cpy'][1][0]*1000:.0f} for an empty program ({num(i['empty']['ours']/i['empty']['cpy'])} times the instructions), {s['asyncio']['ours'][1][0]*1000:.0f} against {s['asyncio']['cpy'][1][0]*1000:.0f} with `asyncio`, `unittest` and `json` imported.")
    if "venv" in R:
        v = R["venv"]["result"]; out.append(f"- **Installation**, in seconds: `python -m venv` {pair(v, 1)}; `pip install --no-binary :all: markupsafe`, which builds `setuptools` too, {pair(v, 3)}; the same again, with the wheel that `pip` kept, {pair(v, 5)}.")
    if "pass" in R:
        v = R["pass"]["result"]; out.append(f"- **Passwords**, in milliseconds: PBKDF2 with SHA-256, 87,000 rounds, {pair(v, 0)}; `scrypt` with n = 16,384, {pair(v, 1)}. With OpenSSL in both.")
    if "spec" in R:
        s = R["spec"]["result"]
        def sec(t, k):
            x = s[t][k]; bad = [q for q in x if "failed" in q]
            return None if bad else st.median(q["cpu"] for q in x)
        def said(t): a, b = sec(t, "ours"), sec(t, "cpy"); return ("failed" if a is None else f"{num(a)} s") + (" (CPython failed)" if b is None else f" against {num(b)}")
        a = sec("replacements", "ours"); b = sec("types, replacements", "ours"); n = {t: re.search(r"(\d+) passed", next((q["last line"] for q in s[t]["ours"] + s[t].get("cpy", []) if "last line" in q), "")) for t in s}
        if None in (sec("numba, first", "ours"), sec("numba, again", "ours")): jit = f"LeanPython fails, and CPython takes {num(sec('numba, first', 'cpy'))} s the first time, when it compiles, and {num(sec('numba, again', 'cpy'))} afterwards"
        else: jit = f"{said('numba, first')} the first time, when it compiles, and {said('numba, again')} afterwards"
        count = lambda t: n[t][1] if n[t] else "?"
        out.append(f"- **leanSpec**, in processor time, `xmss/test_interface.py` ({count('replacements')} tests), whose functions `numba` compiles under CPython. With our replacements, where they run as they are: {'failed' if a is None else num(a) + ' s'}. With the packages of PyPI: without `numba`, {said('no numba')}; with it, {jit}. The {count('types')} tests of its types: {'failed' if b is None else num(b) + ' s'} with our replacements, {said('types')} with the packages of PyPI.")
    (OUT / "speed.md").write_text("\n".join(out) + "\n")
    if t: (OUT / "mean.json").write_text(json.dumps({"time": geo(tr.values()), "instructions": geo(ratio.values())}))
    rows = ["| program | LeanPython (M instructions) | CPython | ratio |" + (" ms | CPython | ratio |" if t else ""), "|---|---|---|---|" + ("---|---|---|" if t else "")]
    for k in sorted(ratio, key=ratio.get, reverse=True):
        rows.append(f"| {k} | {ins['ours'][k]/1e6:.2f} | {ins['cpy'][k]/1e6:.2f} | {ratio[k]:.1f} |" + (f" {t['ours'][k]*1000:.3g} | {t['cpy'][k]*1000:.3g} | {tr[k]:.1f} |" if t else ""))
    if "gen" in R: rows += ["", "| generators, instructions a value | LeanPython | CPython | ratio |", "|---|---|---|---|"] + [f"| {k} | {v['ours']:.0f} | {v['cpy']:.0f} | {v['ours']/v['cpy']:.1f} |" for k, v in R["gen"]["result"].items()]
    if "alloc" in R: rows += ["", "| allocator, medians (least to greatest) | processor s | real s | MB |", "|---|---|---|---|"] + [f"| {p}, {k} | " + " | ".join(f"{m:.2f} ({a:.2f} to {b:.2f})" for m, a, b in v) + " |" for p, d in R["alloc"]["result"].items() for k, v in d.items()]
    if "spec" in R: rows += ["", "| leanSpec | processor s | real s | |", "|---|---|---|---|"] + [f"| {t}, {k} | " + (f"{q['cpu']:.1f} | {q['real']:.1f} | {q['last line']} |" if "cpu" in q else "| | failed: " + " ".join(q["failed"].split())[-200:].replace("|", "/") + " |") for t, d in R["spec"]["result"].items() for k, v in d.items() for q in v]
    rows += ["", "Load of the machine before and after each step: " + "; ".join(f"{k} {v['load'][0]:.1f}, {v['load'][1]:.1f}" for k, v in R.items())]
    (OUT / "speed-table.md").write_text("\n".join(rows) + "\n"); print(f"{OUT}/speed.md\n{OUT}/speed-table.md")


def readme():
    f = pathlib.Path(os.environ.get("README", REPO / "README.md")); x = f.read_text(); m = json.loads((OUT / "mean.json").read_text())
    def put(name, text):
        nonlocal x
        x, n = re.subn(f"(<!-- speed.py {name} -->).*?(<!-- /{name} -->)", lambda q: q[1] + text + q[2], x, flags=re.S); assert n == 1, (name, n)
    put("mean", f"about {m['time']:.1f} times the processor time, {m['instructions']:.2f} times the instructions, geometric means over 64 programs")
    put("figures", "\n\n" + (OUT / "speed.md").read_text().strip() + "\n")
    f.write_text(x); print(f)


lacks = {k: x for k, v in NEEDS.items() if (x := [str(f) for f in v if not f.exists()])}
todo = sys.argv[2:] or [*STEPS, "report"]
if bad := [s for s in todo if s not in ("report", "readme") and s not in STEPS]: sys.exit(f"no such step: {bad}")
for s in sys.argv[2:]:
    if s in lacks: sys.exit(f"{s} needs {', '.join(lacks[s])}: see README.md")
for s in todo:
    if s in ("report", "readme"): globals()[s](); continue
    if s in lacks and s not in R: print(f"{s} left out, it needs {', '.join(lacks[s])}", flush=True); continue
    if s in R and not AGAIN: print(s, "is done", flush=True); continue
    a = os.getloadavg()[0]; t = time.time(); x = STEPS[s](); R[s] = {"load": [a, os.getloadavg()[0]], "result": x}
    FILE.write_text(json.dumps(R, indent=1)); print(f"{s}: {time.time()-t:.0f} s", flush=True)
