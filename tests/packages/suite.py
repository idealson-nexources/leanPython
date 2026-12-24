#!/usr/bin/env python3
"""Run a package's own suite with pytest, file by file, and compare the counts of each file with those of CPython.

    suite.py REFERENCE OUT PYTHON ROOT [--jobs N] [--limit SECONDS] [FILE ...]

REFERENCE: suites/NAME.txt, one line a file, made with CPython; its line `# select:` is the option -m of pytest. PYTHON: the interpreter, in an
environment that has the package and pytest. ROOT: the folder where the names of the files begin. Without FILE: the files of the reference that OUT/all has
not yet, so that a run can be stopped and started again. After a crash, or the time limit of a file, the tests not run yet go on without the one that was
under way. Results: OUT/all, in the form of the reference; OUT/FILE.txt, what pytest said; the end says which files differ.
To make a reference again: the same with CPython for PYTHON; OUT/all then replaces the lines of REFERENCE (without its last line, sorted)."""
import argparse, ast, collections, concurrent.futures as cf, os, subprocess, sys, time

a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
for n in ("reference", "out", "python", "root"): a.add_argument(n)
a.add_argument("files", nargs="*")
a.add_argument("--jobs", type=int, default=2)
a.add_argument("--limit", type=float, default=1800)
a = a.parse_args()
OUT, ROOT, PLUGIN = os.path.abspath(a.out), os.path.abspath(a.root), os.path.join(os.path.dirname(os.path.abspath(__file__)), "suites")
PY = os.path.join(os.path.abspath(os.path.dirname(a.python)), os.path.basename(a.python))  # not resolved: it is that of an environment
SELECT = next((l.split(":", 1)[1].strip() for l in open(a.reference) if l.startswith("# select:")), "")


def read(path):
    """The last counts of each file."""
    return {l.split(" ")[0]: ast.literal_eval(l[l.index("{"):l.rindex("}") + 1]) for l in open(path) if "{" in l and l[0] not in " #"} if os.path.exists(path) else {}


def one(f):
    start = time.time(); base = f"{OUT}/{f.replace('/', '_')}"; journal, log = base + ".j", base + ".txt"; notes, before = [], -1
    for x in (journal, log): open(x, "w").close()
    env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON_LIB", "LEANPYTHON_REPL"))} | {"PYTHONPATH": PLUGIN, "PYTHONDONTWRITEBYTECODE": "1", "JOURNAL": journal}
    cmd = [PY, "-m", "pytest", "-q", "-p", "journal", "-p", "no:cacheprovider", "--tb=short", "-rfE", "--rootdir=" + ROOT, *(["-m", SELECT] if SELECT else []), f]
    for _ in range(60):
        with open(log, "ab") as h:
            p = subprocess.Popen(cmd, cwd=ROOT, env=env, stdin=subprocess.DEVNULL, stdout=h, stderr=h, start_new_session=True)
            try: code = p.wait(a.limit)
            except subprocess.TimeoutExpired: code = "time"
            try: os.killpg(p.pid, 9)  # what the tests started ends too
            except ProcessLookupError: pass
            p.wait()
        lines = [l.rstrip("\n").split("\t") for l in open(journal)]
        done = {l[1] for l in lines if l[0] in "RX"}
        if lines and lines[-1][0] == "E" or code in (2, 3, 4, 5): break
        now = lines[-1][1] if lines and lines[-1][0] == "S" else None
        if now is None and len(done) == before: notes.append(f"{code} stuck"); break
        # the test under way is given up if it crashed, or had the whole time for itself
        if now and (code != "time" or len(done) <= before + 1 and before >= 0 or not done):
            open(journal, "a").write(f"X\t{now}\t{'crash' if code != 'time' else 'too slow'} {code}\n"); notes.append(f"{code} {now}"); done.add(now)
        before = len(done)
    results = {l[1]: l[2] for l in (l.rstrip("\n").split("\t") for l in open(journal)) if l[0] in "RX"}
    counts = dict(sorted(collections.Counter(results.values()).items()))
    with open(OUT + "/all", "a") as h: h.write(f"{f} {counts} {time.time() - start:.0f}s\n" + "".join(f"    {n}\n" for n in notes))
    if counts != ref.get(f): print(f, counts, "CPython:", ref.get(f), *notes, flush=True)


os.makedirs(OUT, exist_ok=True)
ref, done = read(a.reference), read(OUT + "/all")
with cf.ThreadPoolExecutor(a.jobs) as pool: list(pool.map(one, a.files or [f for f in ref if f not in done]))
ours = read(OUT + "/all"); bad = [f for f in ours if ours[f] != ref.get(f)]; total = [collections.Counter(), collections.Counter()]
for f in ours:
    for t, x in zip(total, (ours[f], ref.get(f, {}))): t.update(x)
print(f"{len(ours)} files of {len(ref)}, {len(bad)} differ: {' '.join(bad)}\nours {dict(total[0])}\nCPython {dict(total[1])}")
sys.exit(bool(bad) or len(ours) < len(ref) and not a.files)
