#!/usr/bin/env python3
"""The own tests of packages in pure Python, under CPython 3.12 and under LeanPython, compared test by test.

    pure.py OUT LEANPYTHON CPYTHON [--jobs N] [--limit SECONDS] [--check] [NAME ...]

The packages are the lines of pure.txt. For each: the source archive of PyPI (it has the tests), its checksum verified; one folder of installed packages, read
by both interpreters, so that both run the same files; a copy of the source for each; pytest on each file of tests, in a process of its own, with the plugin
suites/journal.py (or the script of the package, with suites/unittest_journal.py). After a crash or the limit, the tests not run yet go on without the one that was under way. Files whose results differ are then run again,
alone, with both: a difference counts only if it is there both times (`differs`); the others are in `unsteady`.
Results: OUT/NAME/{ours,cpython}.txt (each test and its result), OUT/NAME/differs, OUT/NAME/log-*; OUT/table, one line a package. What is done is not done again:
delete OUT/NAME/done for that."""
import argparse, collections, concurrent.futures as cf, fnmatch, hashlib, io, json, os, re, shlex, shutil, signal, subprocess, sys, tarfile, time, urllib.request

a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
for n in ("out", "leanpython", "cpython"): a.add_argument(n)
a.add_argument("names", nargs="*")
a.add_argument("--jobs", type=int, default=3)
a.add_argument("--limit", type=float, default=600)
a.add_argument("--check", action="store_true", help="CPython only, to see that the tests run at all; its results are kept for the comparison")
a = a.parse_args()
H, OUT = os.path.dirname(os.path.abspath(__file__)), os.path.abspath(a.out)
WHO = {"cpython": os.path.abspath(a.cpython), "ours": os.path.abspath(a.leanpython)}
BASE = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON_LIB", "LEANPYTHON_REPL", "VIRTUAL_ENV"))}
BASE |= {"PIP_DISABLE_PIP_VERSION_CHECK": "1", "PIP_NO_INPUT": "1", "LEAN_ABORT_ON_PANIC": "1", "LEANPYTHON_CACHE": OUT + "/cache"}


def lines(path): return [l.rstrip("\n") for l in open(path, errors="backslashreplace")] if os.path.exists(path) else []


def source(req, to):
    """The source archive of `name==version`, unpacked in `to`."""
    name, version = req.split("==")
    d = json.load(urllib.request.urlopen(f"https://pypi.org/pypi/{name}/{version}/json"))
    u = next(u for u in d["urls"] if u["packagetype"] == "sdist")
    data = urllib.request.urlopen(u["url"]).read()
    assert hashlib.sha256(data).hexdigest() == u["digests"]["sha256"], u["url"]
    with tarfile.open(fileobj=io.BytesIO(data)) as t: t.extractall(to + ".part", filter="data")
    (top,) = os.listdir(to + ".part"); os.rename(f"{to}.part/{top}", to); os.rmdir(to + ".part")


def plain(n):
    """The name of a test without what says which run it is of: folders, addresses of objects."""
    return re.sub(r"0x[0-9a-f]{6,}|/tmp/pure/\w+", "0x", re.sub(r"\b(src|env|tmp|log)-(ours|cpython)(-2)?", r"\1", n))


def run(p, who, f, tag=""):
    """One file of tests: {test: result}."""
    d, base = p["dir"], f"{p['dir']}/log-{who}{tag}/{f.replace('/', '_')}"; os.makedirs(os.path.dirname(base), exist_ok=True)
    journal, log = base + ".j", base + ".txt"; before = -1
    for x in (journal, log): open(x, "w").close()
    tmp = f"/tmp/pure/{hashlib.md5(base.encode()).hexdigest()[:8]}"; shutil.rmtree(tmp, ignore_errors=True); os.makedirs(tmp)  # short: the path of a socket has 107 bytes at most
    env = BASE | p["env"] | {"PYTHONPATH": os.path.join(H, "suites"), "JOURNAL": journal, "PYTHONPYCACHEPREFIX": f"{d}/pyc-{who}", "TMPDIR": tmp, "HOME": tmp, "PATH": f"{d}/env-{who}/bin:" + BASE["PATH"]}
    cmd = [f"{d}/env-{who}/bin/python", "-m", "pytest", "-q", "-p", "journal", "-p", "no:cacheprovider", "--tb=short", "-rfE", *p["options"], f]
    if p["script"]: cmd = [f"{d}/env-{who}/bin/python", H + "/suites/unittest_journal.py", *p["script"].split(","), f]
    for _ in range(40):
        with open(log, "ab") as h:
            q = subprocess.Popen(cmd, cwd=f"{d}/src-{who}/{p['cwd']}", env=env, stdin=subprocess.DEVNULL, stdout=h, stderr=h, start_new_session=True)
            try: code = q.wait(a.limit)
            except subprocess.TimeoutExpired: code = "time"
            try: os.killpg(q.pid, 9)  # what the tests started ends too
            except ProcessLookupError: pass
            q.wait()
        j = [l.split("\t") for l in lines(journal)]; done = {l[1] for l in j if l[0] in "RX"}
        if j and j[-1][0] == "E" or code in (2, 3, 4, 5): break
        now = j[-1][1] if j and j[-1][0] == "S" else None
        if now is None and len(done) == before: break
        if now and (code != "time" or len(done) <= before + 1 and before >= 0 or not done):
            open(journal, "a").write(f"X\t{now}\t{'crash' if code != 'time' else 'too slow'} {code}\n"); done.add(now)
        before = len(done)
    r = {}
    for l in (l.split("\t") for l in lines(journal)):
        if l[0] in "RX" and r.get(plain(l[1])) not in ("failed", "error"): r[plain(l[1])] = l[2]
    if code not in (0, 1, 5): r[f"{f} (the file)"] = f"exit {code}"  # nothing collected, or it did not end by itself
    shutil.rmtree(tmp, ignore_errors=True)
    return r


def package(line):
    name, req, needs, paths, options = (x.strip() for x in (line.split("|") + ["", ""])[:5]); d = f"{OUT}/{name}"
    if os.path.exists(d + "/done"): return
    start = time.time(); os.makedirs(d, exist_ok=True)
    words = shlex.split(options); env = dict(w[1:].split("=", 1) for w in words if w[0] == "$"); at = [w[1:] for w in words if w[0] == "@"]; skip = [w[1:] for w in words if w[0] == "!"]; script = [w[1:] for w in words if w[0] == "+"]
    p = {"dir": d, "env": env, "cwd": at[0] if at else ".", "options": [w for w in words if w[0] not in "$@!+"], "script": script[0] if script else ""}
    site = d + "/site"
    if not os.path.exists(d + "/ready"):
        for x in os.listdir(d): shutil.rmtree(f"{d}/{x}", ignore_errors=True)
        source(req, d + "/src-cpython"); shutil.copytree(d + "/src-cpython", d + "/src-ours", symlinks=True)
        subprocess.run([WHO["cpython"], "-m", "venv", d + "/env-cpython"], env=BASE, check=True)
        with open(d + "/pip.txt", "w") as h:
            if subprocess.run([d + "/env-cpython/bin/python", "-m", "pip", "install", "--no-compile", "--only-binary=:all:", "--target", site, req, *shlex.split(needs)], env=BASE, stdout=h, stderr=h).returncode:
                print(f"{name}: pip failed: {lines(d + '/pip.txt')[-1]}", flush=True); return
        subprocess.run([WHO["ours"], "-m", "venv", "--without-pip", d + "/env-ours"], env=BASE, check=True)
        for w in WHO: open(f"{d}/env-{w}/lib/python3.12/site-packages/shared.pth", "w").write(site + "\n")
        open(d + "/ready", "w").close()
    root = f"{d}/src-cpython/{p['cwd']}"
    if "site:" in paths:  # the tests are in the installed package
        os.makedirs(root + "/empty", exist_ok=True); os.makedirs(f"{d}/src-ours/{p['cwd']}/empty", exist_ok=True); p["cwd"] += "/empty"; root = site; paths = paths.replace("site:", "")
    files = []
    for x in paths.split():
        x, _, glob = x.partition(":"); pats = glob.split(",") if glob else ["test_*.py", "*_test.py"]
        if os.path.isfile(f"{root}/{x}"): files.append(x); continue
        if p["script"]:  # the names that the script of the package takes: the folders that hold tests
            files += sorted(e for e in os.listdir(f"{root}/{x}") if os.path.isdir(f"{root}/{x}/{e}") and any(g.startswith("test") for g in os.listdir(f"{root}/{x}/{e}"))); continue
        files += sorted(os.path.relpath(os.path.join(b, f), root) for b, _, fs in os.walk(f"{root}/{x}") for f in fs if any(fnmatch.fnmatch(f, g) for g in pats))
    files = [(f"{site}/{f}" if root == site else f) for f in files if not any(fnmatch.fnmatch(f, s) for s in skip)]
    got = {w: {} for w in WHO}; per = {}
    kept = d + "/first-cpython.json"
    if os.path.exists(kept): per = {("cpython", f): {plain(n): x for n, x in r.items()} for f, r in json.load(open(kept)).items() if f in files}
    with cf.ThreadPoolExecutor(a.jobs) as pool:
        todo = {pool.submit(run, p, w, f): (w, f) for f in files for w in WHO if (w, f) not in per and not (a.check and w == "ours")}
        for t in cf.as_completed(todo): per[todo[t]] = t.result()
    json.dump({f: r for (w, f), r in per.items() if w == "cpython"}, open(kept, "w"))
    for (w, f), r in per.items(): got[w].update({plain(n): x for n, x in r.items()})
    if a.check:
        print(f"{req} | {len(files)} | {dict(collections.Counter(got['cpython'].values()))} | {time.time() - start:.0f} s", *[n for n, r in got["cpython"].items() if n.endswith("(the file)")][:3], flush=True); return
    differ, unsteady = [], []
    for f in files:
        if per["ours", f] == per["cpython", f]: continue
        two = {w: run(p, w, f, "-2") for w in ("cpython", "ours")}  # alone
        for n in sorted({*per["ours", f], *per["cpython", f], *two["ours"], *two["cpython"]}):
            one, again = [(x("cpython").get(n), x("ours").get(n)) for x in (lambda w: per[w, f], lambda w: two[w])]
            if again[0] != again[1] and one[0] != one[1]: differ.append(f"{n}\tCPython {again[0]}\tours {again[1]}")
            elif one[0] != one[1] or again[0] != again[1]: unsteady.append(f"{n}\tfirst: CPython {one[0]}, ours {one[1]}\talone: CPython {again[0]}, ours {again[1]}")
    for w in WHO: open(f"{d}/{w}.txt", "w").write("".join(f"{n}\t{r}\n" for n, r in sorted(got[w].items())))
    open(d + "/differs", "w").write("".join(x + "\n" for x in differ)); open(d + "/unsteady", "w").write("".join(x + "\n" for x in unsteady))
    c = {w: collections.Counter(got[w].values()) for w in WHO}; say = lambda c: ", ".join(f"{v} {k}" for k, v in sorted(c.items()))
    with open(OUT + "/table", "a") as h: h.write(f"{req} | {len(files)} | {say(c['cpython'])} | {say(c['ours'])} | {len(differ)} | {len(unsteady)} | {time.time() - start:.0f} s\n")
    print(lines(OUT + "/table")[-1], flush=True); open(d + "/done", "w").close()


for s in (signal.SIGINT, signal.SIGQUIT, signal.SIGHUP): signal.signal(s, lambda *_: sys.exit(1))  # a shell ignores them for what it starts with `&`, and the tests would inherit that
os.makedirs(OUT, exist_ok=True)
table = {l.split("|")[0].strip(): l for l in lines(H + "/pure.txt") if "|" in l and l[0] != "#"}
for n in a.names or list(table):
    try: package(table[n])
    except Exception as e: print(f"{n}: {type(e).__name__}: {e}", flush=True)
