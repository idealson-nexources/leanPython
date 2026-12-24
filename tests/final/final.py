"""The whole of CPython's test suite, in parts, ours and CPython's, resumable.

  final.py run our [BIN]  run what has no result yet for this binary (its hash is the key); BIN: by default that of WT
  final.py run cpy PYTHON the same with CPython
  final.py slow PYTHON    the tests that exceeded their time in the pass, alone, without a limit, with ours and with CPython
  final.py table                        the table: ours against CPython, with the reason of each difference (known.txt)
  final.py names                        the parts and how each is run

Before the first test every part is imported once, which fills a cache of compiled code made for this binary: the tests see what a user sees
from the second run on. COLD=1 leaves this out, and the cache of the user is used.
PYC=1 (with another OUT) starts with a `.pyc` file for each file of the suite: two.py then compares the two passes. EMBED names the prefix where the measured binary is installed (`-m _dev install PREFIX`), with `bin/Programs/_testembed` linked with its libpython.
Environment: WT worktree whose library and tests/cpython/run.py are used: default: the repository of this script; OUT folder of the results (default
.lake/final/out); JOBS (default 3); ONLY regular expression on names; AGAIN=1 to run again what crashed or exceeded its time.
A part is a file, or a file of a package. One that crashes is run class by class, then the results are added. One that does not finish in
its time is run again after all the others, alone, class by class if need be: what exceeds then is "too slow".
CPython's test modules in C, and what replaces the functions that the binary lacks, are compiled for the binary at the first run
(or taken from the folder MODS).
Results are lines of JSON, appended as they come: the run may be stopped and started again at any time."""
import collections, concurrent.futures, hashlib, json, os, re, shutil, signal, subprocess, sys, tempfile, threading, time

HERE = os.path.dirname(os.path.abspath(__file__))
S = os.environ.get("FINAL_WORK", os.path.join(HERE, "../../.lake/final"))  # what is prepared once (README.md here)
WT = os.environ.get("WT", os.path.realpath(HERE + "/../.."))
OUT = os.environ.get("OUT", S + "/out")
SUITE = S + "/ct"            # library of CPython 3.12.16 with `test`
CHECKOUT = S + "/cpython"    # sources of CPython 3.12.16, for its test modules in C
MODS = os.environ.get("MODS", "")  # those modules, compiled for the binary
EMBED = os.environ.get("EMBED", "")  # prefix of an installation (`-m _dev install`) with `bin/Programs/_testembed`
CACHE = ""  # of compiled code
OWN_SUITE = ""  # the copy of the suite that the pass uses
JOBS = int(os.environ.get("JOBS", "3"))
ONLY = re.compile(os.environ.get("ONLY", ""))
# seconds for a part, and for one test
T, LIMIT = 900, 100
SLOW_TEST = {"test_tokenize": 400, "test_weakref": 200, "test_multiprocessing_spawn": 300, "test_multiprocessing_forkserver": 300}
# start with the library inside the binary: they look at how the library is found, or write their own
EMBEDDED = ("test_embed", "test_importlib", "test_import", "test_compileall", "test_py_compile")
# not divided by files: the package itself says what to load
WHOLE = ("test_import", "test_module", "test_dataclasses", "test_cppext", "test_unittest", "test_gdb", "test_tkinter", "test_ttk")
# classes that a package defines itself, beside its files
OWN = {"test_json": ["TestPyTest", "TestCTest"]}


def parts():
    root = SUITE + "/test"
    out = []
    for n in sorted(os.listdir(root)):
        p = os.path.join(root, n)
        if n.startswith("test_") and n.endswith(".py"): out.append(n[:-3])
        elif n.startswith("test_") and os.path.isfile(p + "/__init__.py"):
            subs = []
            for d, dirs, files in os.walk(p):
                dirs[:] = sorted(x for x in dirs if os.path.isfile(os.path.join(d, x, "__init__.py")))
                for f in sorted(files):
                    if f.startswith("test_") and f.endswith(".py"):
                        subs.append(os.path.relpath(os.path.join(d, f), root)[:-3].replace("/", "."))
            out += [n] if n in WHOLE or not subs else [n] * (n in OWN) + subs
    return out


def environment(tag, name, exe="", limit=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON"))}
    env["LIMIT"] = str(SLOW_TEST.get(name.split(".")[0], LIMIT) if limit is None else limit)
    # built from source, CPython has its own library with the tests
    if tag == "cpy" and os.path.isdir(os.path.join(os.path.dirname(exe), "Lib/test")): return env
    if tag == "cpy" or name.split(".")[0] in EMBEDDED: env["PYTHONPATH"] = f"{MODS}:{OWN_SUITE or SUITE}" if tag != "cpy" else SUITE
    else: env["LEANPYTHON_LIB"] = f"{WT}/PythonLib/src:{WT}/PythonLib/cpython:{MODS}:{OWN_SUITE or SUITE}"
    if tag != "cpy": env["LD_PRELOAD"] = MODS + "/missing.so"
    # its own cache of compiled code, filled before the tests: what a user has from the second run on
    if tag != "cpy" and CACHE: env["LEANPYTHON_CACHE"] = CACHE
    return env


CLASSES = """
import importlib, sys, unittest
m = importlib.import_module('test.' + sys.argv[1])
seen = {}
def walk(s):
    for t in s:
        if isinstance(t, unittest.TestSuite): walk(t)
        else: seen[type(t).__qualname__ if type(t).__module__ == m.__name__ else '*'] = 1
walk(unittest.defaultTestLoader.loadTestsFromModule(m))
bad = '*' in seen or 'load_tests' in vars(m) or any('.' in x or not hasattr(m, x) for x in seen)
print('CLASSES', '*' if bad else ' '.join(seen))
"""


def launch(tag, exe, name, args, log, seconds, limit=None):
    """Exit status, or HANG; the log has everything."""
    where = tempfile.mkdtemp(prefix="final-")
    if EMBED and tag != "cpy" and name.split(".")[0] == "test_embed": exe = EMBED + "/bin/python3.12"
    try:
        with open(log, "wb") as f:
            p = subprocess.Popen([exe, *args], env=environment(tag, name, exe, limit), stdout=f, stderr=f, stdin=subprocess.DEVNULL, cwd=where, start_new_session=True)
            try: code = p.wait(seconds)
            except subprocess.TimeoutExpired: code = "HANG"
            try: os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError: pass
            p.wait()
        return code
    finally: shutil.rmtree(where, ignore_errors=True)


def read(log):
    text = open(log, errors="replace").read()
    m = re.search(r"^RESULT \S+ run (\d+) fail (\d+) err (\d+) skip (\d+)", text, re.M)
    # what each failure ends with
    ends, lines, i = {}, text.splitlines(), 0
    while i < len(lines):
        h = lines[i] == "=" * 70 and i + 1 < len(lines) and re.match(r"(FAIL|ERROR): (.*)$", lines[i + 1])
        i += 1
        if not h: continue
        while i < len(lines) and lines[i] != "-" * 70: i += 1
        said, lacks, last = "", "", ""
        i += 1
        while i < len(lines) and lines[i] not in ("=" * 70, "-" * 70):
            l = lines[i]; i += 1
            if l.strip(): last = l
            if re.match(r"([A-Za-z_][\w.]*(Error|Exception|Interrupt|Exit|Warning|Failed|Group)|TooSlow)\b", l): said = l
            if n := re.search(r"NotImplementedError: (_?Py\w+)", l): lacks = "lacks " + n[1]
        ends.setdefault((h[1], h[2]), lacks or (said or last)[:200])
    def end(kind, what): return ends.get((kind, what), "")
    bad = [[kind, (f"{where}" if "." in where else f"{where}.{test}") + (" " + rest.strip() if rest.strip() else ""), end(kind, f"{test} ({where}){rest}")]
           for kind, test, where, rest in re.findall(r"^(FAIL|ERROR): (\S+) \(([^)\n]*)\)(.*)$", text, re.M)]
    bad += [[kind, what, end(kind, what)] for kind, what in re.findall(r"^(FAIL|ERROR): ([^(\n]+)$", text, re.M)]
    skips = re.findall(r"^SKIP (.*?) \| (.*)$", text, re.M)
    last = [l for l in text.splitlines() if l.strip()][-1:]
    return m and [int(x) for x in m.groups()], bad, skips, "".join(last)[:200]


def one(tag, exe, name, alone=False):
    start = time.time()
    run = WT + "/tests/cpython/run.py"
    logs = f"{OUT}/{tag}"
    log = f"{logs}/{name}.txt"
    code = launch(tag, exe, name, [run, name, *OWN.get(name, [])], log, T)
    n, bad, skips, last = read(log)
    if n is None and re.match(r"(unittest\.case\.SkipTest|test\.support\.ResourceDenied)\b", last): code, n = "skipped", [0, 0, 0, 1]
    r = {"name": name, "code": code, "counts": n, "bad": bad, "skips": skips, "last": last}
    if n is None and (code == "HANG" and alone or isinstance(code, int) and (code < 0 or code > 128)):
        # class by class: what crashes or hangs is then known, and the rest counts
        listing = log + ".classes"
        launch(tag, exe, name, ["-c", CLASSES, name], listing, 200)
        m = re.search(r"^CLASSES (.*)$", open(listing, errors="replace").read(), re.M)
        if m and m[1] not in ("", "*"):
            total, bad, broken, skips = [0, 0, 0, 0], [], [], []
            for c in m[1].split():
                log = f"{logs}/{name}.{c}.txt"
                code = launch(tag, exe, name, [run, name, c], log, T)
                n, b, k, last = read(log)
                if n is None: broken.append([c, code, last])
                else: total = [x + y for x, y in zip(total, n)]; bad += b; skips += k
            r = {"name": name, "code": "parts", "counts": total, "bad": bad, "broken": broken, "skips": skips, "first": r["code"]}
    r["seconds"] = round(time.time() - start)
    return r


def load(tag, key=None):
    out = {}
    try:
        with open(f"{OUT}/{tag}.jsonl") as f:
            for l in f:
                try: r = json.loads(l)
                except ValueError: continue  # the line that an interruption cut
                if key is None or r["exe"] == key: out[r["name"]] = r
    except FileNotFoundError: pass
    return out


def git(*a): return subprocess.run(["git", "-C", WT, *a], capture_output=True, text=True).stdout.strip()


def copy_suite(to):
    """The suite without any compiled code beside it: the `.pyc` files of ours that earlier runs left change results (test_sys_settrace, test_tracemalloc)."""
    if os.path.isdir(to): return
    os.makedirs(os.path.dirname(to), exist_ok=True)
    shutil.rmtree(to + ".n", ignore_errors=True)
    shutil.copytree(SUITE, to + ".n", symlinks=True, ignore=lambda d, names: ["__pycache__", "test"] if os.path.samefile(d, SUITE) else ["__pycache__"])
    shutil.copytree(os.path.realpath(SUITE + "/test"), to + ".n/test", symlinks=True, ignore=shutil.ignore_patterns("__pycache__"))
    # what tests look for beside the library, as in a checkout
    for x in "Tools", "Modules", "Parser", "Doc":
        if not os.path.lexists(y := os.path.join(os.path.dirname(to), x)): os.symlink(f"{CHECKOUT}/{x}", y)
    os.symlink(CHECKOUT + "/Lib/idlelib", to + ".n/idlelib")
    os.rename(to + ".n", to)


def fill(exe):
    """Import every part once, so that the tests read all their code from the cache; what an import cannot do is left to the tests."""
    if os.path.exists(CACHE + "/filled"): return
    os.makedirs(CACHE, exist_ok=True)
    start = time.time()
    logs = CACHE + ".logs"
    os.makedirs(logs, exist_ok=True)
    with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
        codes = list(pool.map(lambda n: launch("our", exe, n, ["-c", f"import test.{n}"], f"{logs}/{n}.txt", 200), [n for n in parts() if ONLY.search(n)]))
    n = sum(len(fs) for _, _, fs in os.walk(CACHE))
    open(CACHE + "/filled", "w").write(f"{n} files of compiled code made before the tests, by importing the {len(codes)} parts ({sum(c == 0 for c in codes)} without an error)")
    print(open(CACHE + "/filled").read(), f"{time.time() - start:.0f} s", flush=True)


def main_run(tag, exe):
    global MODS, CACHE, OWN_SUITE
    if not os.path.isfile(WT + "/tests/cpython/run.py"): sys.exit("WT: the worktree whose library and runner are used (WT=WORKTREE final.py run ...)")
    os.makedirs(f"{OUT}/{tag}", exist_ok=True)
    # started in the background, a shell makes it ignore these, and so would the tests: a handler becomes the default in a new program
    for x in signal.SIGINT, signal.SIGQUIT, signal.SIGHUP: signal.signal(x, signal.default_int_handler)
    if tag != "cpy":
        # the binary may be rebuilt meanwhile: run a copy
        exe = os.path.realpath(exe or WT + "/.lake/build/bin/leanPython")
        key = hashlib.sha256(open(exe, "rb").read()).hexdigest()[:16]
        copy = f"{OUT}/{tag}/leanPython-{key}"
        if not os.path.exists(copy): shutil.copy2(exe, copy + ".n"); os.rename(copy + ".n", copy)
        built = time.strftime("%Y-%m-%d %H:%M", time.localtime(os.path.getmtime(exe)))
        exe = copy
        MODS = MODS or f"{OUT}/{tag}/mods-{key}"
        if not os.path.exists(MODS):
            p = subprocess.run([WT + "/tests/capi/testmods.sh", CHECKOUT, exe, MODS + ".n"], capture_output=True, text=True)
            if p.returncode: sys.exit("testmods.sh: " + p.stdout + p.stderr)
            os.rename(MODS + ".n", MODS)
        # for programs started with -I, which ignore PYTHONPATH
        site = subprocess.run([exe, "-I", "-c", "import site; print(site.getsitepackages()[0])"], capture_output=True, text=True).stdout.strip()
        if site.startswith(OUT):
            os.makedirs(site, exist_ok=True)
            # links, not a .pth file: test_site skips a test if it finds one
            for x in os.listdir(MODS):
                if x.endswith((".so", ".py")) and not os.path.lexists(f"{site}/{x}"): os.symlink(f"{MODS}/{x}", f"{site}/{x}")
        OWN_SUITE = f"{OUT}/{tag}/suite-{key}/Lib"
        copy_suite(OWN_SUITE)
        if os.environ.get("PYC") and not os.path.exists(OWN_SUITE + "/compiled"):
            subprocess.run([exe, "-m", "compileall", "-q", "-j", "3", OWN_SUITE + "/test"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            open(OWN_SUITE + "/compiled", "w").close()
        # test_embed wants the interpreter, `Programs/_testembed` beside it and the library that this program loads under one prefix
        if EMBED:
            if hashlib.sha256(open(EMBED + "/bin/python3.12", "rb").read()).hexdigest()[:16] != key: sys.exit("EMBED: another interpreter than the one measured")
            if not os.path.exists(EMBED + "/bin/Programs/_testembed"): sys.exit("EMBED: no bin/Programs/_testembed")
            # test_set_config starts it with -I, which ignores PYTHONPATH
            site = EMBED + "/lib/python3.12/site-packages"
            os.makedirs(site, exist_ok=True)
            for x in [f"{OWN_SUITE}/test"] + [f"{MODS}/{x}" for x in os.listdir(MODS) if x.endswith((".so", ".py"))]:
                y = f"{site}/{os.path.basename(x)}"
                if os.path.islink(y): os.unlink(y)
                os.symlink(x, y)
        if not os.environ.get("COLD"):
            CACHE = f"{OUT}/{tag}/cache-{key}"
            fill(exe)
    else:
        exe = os.path.abspath(exe)
        key, built = subprocess.run([exe, "-VV"], capture_output=True, text=True).stdout.strip(), ""
    dirty = git("status", "--porcelain", "--", ":!tests/final/results", ":!tests/packages/results", ":!tests/odoo/results").splitlines()
    about = {"exe": key, "built": built, "commit": git("log", "-1", "--format=%h %cd %s", "--date=iso"), "tree": "clean" if not dirty else f"{len(dirty)} files changed",
             "cache": open(CACHE + "/filled").read() if CACHE else "", "embed": EMBED, "pyc": tag != "cpy" and os.path.exists(OWN_SUITE + "/compiled"),
             "wt": WT, "jobs": JOBS, "at": time.strftime("%Y-%m-%d %H:%M"), "missing": open(MODS + "/missing.txt").read().split() if tag != "cpy" else []}
    with open(f"{OUT}/{tag}.about.jsonl", "a") as f: f.write(json.dumps(about) + "\n")
    print(f"{key}: worktree {WT} at {about['commit']}, {about['tree']}; {len(about['missing'])} functions of the C API missing", flush=True)
    done = load(tag, key)
    if os.environ.get("AGAIN"): done = {n: r for n, r in done.items() if r["counts"] is not None and not r.get("broken")}
    todo = [n for n in parts() if n not in done and ONLY.search(n)]
    print(f"{len(done)} parts have a result, {len(todo)} to run", flush=True)
    lock, count = threading.Lock(), 0
    with open(f"{OUT}/{tag}.jsonl", "a") as f:
        def put(r, of):
            nonlocal count
            r["exe"] = key
            with lock:
                f.write(json.dumps(r) + "\n"); f.flush()
                count += 1
                print(f"[{count}/{of}] {r['name']} {r['code']} {r['counts']} {r['seconds']} s", "" if r["counts"] else r.get("last", ""), flush=True)
                done[r["name"]] = r
        with concurrent.futures.ThreadPoolExecutor(JOBS) as pool:
            list(pool.map(lambda n: put(one(tag, exe, n), len(todo)), todo))
        again = [n for n, r in done.items() if r["code"] == "HANG" and ONLY.search(n)]
        if again: print(f"{len(again)} exceeded {T} s: again, alone", flush=True)
        count = 0
        for n in again: put(one(tag, exe, n, True) | {"alone": True}, len(again))


def slow(cpython):
    global MODS, CACHE, OWN_SUITE
    if not os.path.isfile(WT + "/tests/cpython/run.py"): sys.exit("WT: the worktree of the pass")
    done = {(r["exe"], r["test"]) for r in load_slow()}
    os.makedirs(OUT + "/slow", exist_ok=True)
    for n, r in load("our").items():
        tests = sorted({base(x[1]) for x in r["bad"] if len(x) > 2 and "TooSlow" in x[2]})
        for t in tests:
            if (r["exe"], t) in done or not ONLY.search(n): continue
            # `test_json.test_recursion` stands under its module's name; what is inherited may stand under another: then the class is unknown here
            short = t.removeprefix(f"test.{n}.")
            res = {"exe": r["exe"], "part": n, "test": t, "load": round(os.getloadavg()[0], 1)}
            for tag, exe in ("our", f"{OUT}/our/leanPython-{r['exe']}"), ("cpy", os.path.abspath(cpython)):
                MODS, CACHE = f"{OUT}/our/mods-{r['exe']}", f"{OUT}/our/cache-{r['exe']}"
                if not os.path.isdir(CACHE): CACHE = ""
                OWN_SUITE = f"{OUT}/our/suite-{r['exe']}/Lib"
                if not os.path.isdir(OWN_SUITE): OWN_SUITE = ""
                log = f"{OUT}/slow/{tag}-{t}.txt"
                start = time.time()
                code = launch(tag, exe, n, [WT + "/tests/cpython/run.py", n, short], log, 3600, 0)
                c, bad, _, last = read(log)
                res[tag] = {"code": code, "counts": c, "right": bool(c and c[0] and not any(c[1:])), "seconds": round(time.time() - start, 1), "last": last}
            with open(OUT + "/slow.jsonl", "a") as f: f.write(json.dumps(res) + "\n")
            print(t, *(f"{tag}: {'right' if res[tag]['right'] else res[tag]['last'][:100]} {res[tag]['seconds']} s" for tag in ("our", "cpy")), "load", res["load"], flush=True)


def load_slow():
    try: return [json.loads(l) for l in open(OUT + "/slow.jsonl")]
    except FileNotFoundError: return []


def known():
    """Lines `regular expression | kind | reason`; kinds: limit, cpython (its own test or installation is wrong), todo."""
    out = []
    for l in open(HERE + "/../cpython/known.txt"):
        if l.strip() and not l.startswith("#"):
            p, kind, why = [x.strip() for x in l.split(" | ", 2)]
            out.append((re.compile(p), kind, why))
    return out


def only_ours(ours, theirs):
    """The skips that CPython does not have, as tests/cpython/skips.py finds them; those of a whole class are seen by the number of tests."""
    left = collections.Counter(i for i, _ in ours) - collections.Counter(i for i, _ in theirs)
    out = []
    for test, why in ours:
        if left[test] > 0: left[test] -= 1; out.append((test, why))
    return out


def base(t): return t.split(" ")[0]


def table():
    ours, theirs, rules = load("our"), load("cpy"), known()
    for tag, rs in ("our", ours), ("cpy", theirs):
        keys = {r["exe"] for r in rs.values()}
        if len(keys) > 1: print(f"! results of {len(keys)} different programs together: not one measure\n")
        try: abouts = [a for a in map(json.loads, open(f"{OUT}/{tag}.about.jsonl")) if a["exe"] in keys]
        except FileNotFoundError: abouts = []
        if len({(a["commit"], a["tree"]) for a in abouts}) > 1: print("! the worktree changed between two runs\n")
        for a in {(a["exe"], a["commit"], a["tree"]): a for a in abouts}.values():
            print(f"{tag}: `{a['exe']}`{' built ' + a['built'] if a['built'] else ''}; library and runner of {a['commit']} ({a['tree']})\n")
            if a.get("cache"): print(f"With a full cache: {a['cache']}. The suite itself starts {'with the `.pyc` files of ours' if a.get('pyc') else 'without any `.pyc` file'}.\n")
            if tag == "our" and not a.get("embed"): print("Without `_testembed`: most tests of test_embed are skipped.\n")
            if tag == "our": print(f"{len(a['missing'])} functions of the C API that CPython's test modules use are missing: {' '.join(a['missing'])}\n")
        if not abouts: print(f"{tag}: {', '.join(sorted(keys))}\n")
    n_run = n_theirs = n_ours = same = clean = 0
    failures, lost, skipped, late = [], [], [], []   # (part, number, kind, reason, tests)
    alone = {(r["exe"], r["test"]): r for r in load_slow()}
    rows, not_run, no_ref = [], [], []
    for n in parts():
        a, b = ours.get(n), theirs.get(n)
        if a is None: not_run.append(n); continue
        n_run += 1
        if b is None or b["counts"] is None: no_ref.append(n); b = None
        # a file skipped as a whole has no test that ran
        ca = a["counts"] if a["counts"] and a["code"] != "skipped" else [0] * 4
        cb = b["counts"] if b and b["code"] != "skipped" else [0] * 4
        n_ours += ca[0]; n_theirs += cb[0]
        alike = {base(x[1]) for x in b["bad"]} if b else set()
        notes, seen = {}, set()
        for x in a["bad"]:
            t, end = base(x[1]), x[2] if len(x) > 2 else ""
            if t in seen: continue
            seen.add(t)
            if t in alike: same += 1; continue
            if "TooSlow" in end:
                r = alone.get((a["exe"], t))
                if r and r["our"]["right"]:
                    late.append((n, 1, "", f"{r['our']['seconds']:.0f} s, CPython {r['cpy']['seconds']:.0f} s ({r['our']['seconds'] / max(r['cpy']['seconds'], .1):.1f} times)", [t]))
                    notes.setdefault(("late", late[-1][3]), []).append(t); continue
            if end.startswith("lacks "): k = ("missing", "function of the C API missing: " + end[6:])
            else: k = next(((k, w) for p, k, w in rules if p.search(x[1])), None)
            if k is None and "TooSlow" in end: k = ("slow", f"alone: {r['our']['last']}" if r else f"beyond its time ({LIMIT} s for most), not run alone yet: `final.py slow`")
            if k is None: k = ("?", end or "no message")
            notes.setdefault(k, []).append(t)
        for (k, why), ts in notes.items():
            if k != "late": failures.append((n, len(ts), k, why, ts))
        note = [(f"{len(ts)} right when alone: {why}" if k == "late" else f"{len(ts)} fail: {why}") + (f" ({', '.join(t.split('.')[-1] for t in ts[:6])})" if k in ("?", "slow", "late") else "") for (k, why), ts in notes.items()]
        # what gave no result: counted by CPython's tests that did not run here
        less = max(0, cb[0] - ca[0])
        whole = a["code"] == "skipped" and not (b and b["code"] == "skipped")
        if a["counts"] is None or a.get("broken"):
            for c, code, last in a.get("broken") or [["the whole file", a["code"], a["last"]]]:
                kind = "too slow" if code == "HANG" else f"crash {code}" if isinstance(code, int) and (code < 0 or code > 128) else f"no result {code}"
                lost.append((n, less, kind, "" if kind == "too slow" else last, [c])); less = 0
                note.append(f"{c}: {kind}" + ("" if kind == "too slow" else f": {last}"))
        elif whole: skipped.append((n, less, "", a["last"][:120], [n])); note.append("skipped as a whole: " + a["last"][:100])
        else:
            by = {}
            for t, why in only_ours(a["skips"], b["skips"]) if b else []: by.setdefault(why[:120], []).append(t)
            for why, ts in by.items():
                k = sum(not t.startswith("setUp") for t in ts)
                if k < len(ts): k += less; less = 0
                skipped.append((n, k, "", why, ts)); note.append(f"{k} skipped only here: {why}")
            if less: skipped.append((n, less, "", "tests that are not there, without a reason", [])); note.append(f"{less} tests fewer than CPython")
        clean += not note
        if note or os.environ.get("ALL"):
            show = lambda c, r: f"{c[0]} / {c[1] + c[2]} / {c[3]} / {r['seconds']}" if r else "-"
            rows.append(f"| {n} | {show(ca, a)} | {show(cb, b)} | {'; '.join(note)} |".replace("\n", " "))
    f, l, k, w = (sum(x[1] for x in xs) for xs in (failures, lost, skipped, late))
    print(f"{n_run} parts of {len(parts())}, {clean} of them as CPython. In these parts CPython runs {n_theirs} tests, LeanPython {n_ours}.\n")
    print("| tests | number |\n|---|---|")
    print(f"| fail here only | {f} |\n| without a result (crash or too slow) | {l} |\n| skipped here only | {k} |\n| too slow in the pass, right when run alone | {w} |\n| fail in both | {same} |")
    if n_theirs: print(f"\nAs CPython: {100 * (1 - (f + l + k + w) / n_theirs):.2f} % of its {n_theirs} tests, the four first lines counted against us.")

    def tell(title, xs):
        if not xs: return
        by = {}
        for n, c, kind, why, ts in xs:
            e = by.setdefault((kind, why), [0, []]); e[0] += c
            e[1].append(n + (f": {', '.join(t.split('.')[-1] for t in ts[:5])}{'…' if len(ts) > 5 else ''}" if kind and kind not in ("limit", "cpython", "todo") else ""))
        print(f"\n{title}\n")
        for (kind, why), (c, where) in sorted(by.items(), key=lambda x: -x[1][0]):
            print(f"- {c} {'[' + kind + '] ' if kind else ''}{why} ({'; '.join(where[:12])}{'…' if len(where) > 12 else ''})")
    tell("**Failures, by reason** (limit: in the README; cpython: its own test or installation; missing: a function of the C API; ?: to be explained)", failures)
    tell("**Without a result**, in tests that CPython runs there", lost)
    tell("**Skipped here only**", skipped)
    if late:
        print("\n**Too slow in the pass, right when run alone**\n")
        for n, c, kind, why, ts in late: print(f"- {ts[0]}: {why}")
    if no_ref: print(f"\nWithout a result of CPython: {' '.join(no_ref)}")
    if not_run: print(f"\nNot run yet ({len(not_run)}): {' '.join(not_run)}")
    print("\n| file | LeanPython (run / failed / skipped / s) | CPython | what differs |\n|---|---|---|---|")
    print("\n".join(rows))


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["run", "our"]: main_run("our", None)
        case ["run", tag, exe]: main_run(tag, exe)
        case ["slow", exe]: slow(exe)
        case ["table"]: table()
        case ["names"]:
            for n in parts(): print(n, "embedded" if n.split(".")[0] in EMBEDDED else "")
        case _: sys.exit(__doc__)
