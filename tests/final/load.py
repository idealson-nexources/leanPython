"""load.py TIMES LOAD WHO PART TEST: one test of CPython's suite many times on a busy machine; what does not end is looked at with gdb before it is stopped.

TEST: a test, a class, or "" for the whole part. ENDS (60): seconds after which it is held to be blocked.
LOAD: how many processes that only compute run beside it. WHO: `cpy`, or OUT=WORKTREE, a folder of measure.sh and its clone. FINAL_WORK and JOBS (default 3) as for final.py.
A line for each kind of result; the logs of what failed stay in FINAL_WORK/load."""
import collections, concurrent.futures as cf, glob, hashlib, os, re, shutil, signal, subprocess, sys, tempfile
if len(sys.argv) != 6: sys.exit(__doc__)
times, load, who, part, test = int(sys.argv[1]), int(sys.argv[2]), *sys.argv[3:]
H = os.path.dirname(os.path.abspath(__file__)); S = os.environ.get("FINAL_WORK", os.path.realpath(H + "/../../.lake/final")); ENDS = int(os.environ.get("ENDS", 60))
env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON"))} | {"LIMIT": "0"}
if who == "cpy": exe, wt, tag = S + "/python/python", H + "/../..", "cpy"; env["PYTHONPATH"] = S + "/ct"
else:
    out, wt = map(os.path.realpath, who.split("=")); exe = out + "/leanPython"; k = hashlib.sha256(open(exe, "rb").read()).hexdigest()[:16]; m = f"{out}/our/mods-{k}"; tag = os.path.basename(out)
    env |= {"LEANPYTHON_CACHE": f"{out}/our/cache-{k}", "LEANPYTHON_LIB": f"{wt}/PythonLib/src:{wt}/PythonLib/cpython:{m}:{S}/ct", "LD_PRELOAD": m + "/missing.so"}
# a script that starts this with `&` has made it deaf to SIGINT, and so its children: `interrupt_main` would do nothing
signal.signal(signal.SIGINT, signal.default_int_handler)
logs = S + "/load"; os.makedirs(logs, exist_ok=True)


def one(n):
    d = tempfile.mkdtemp(prefix="load-"); log = f"{logs}/{tag}-{part}.{test}-{load}-{n}.txt"
    with open(log, "wb") as f:
        p = subprocess.Popen([exe, wt + "/tests/cpython/run.py", part, *test.split()], env=env, stdout=f, stderr=f, stdin=subprocess.DEVNULL, cwd=d, start_new_session=True)
        try: code = p.wait(ENDS)
        except subprocess.TimeoutExpired:
            code = "HANG"
            for q in subprocess.run(["pgrep", "-s", str(p.pid)], capture_output=True, text=True).stdout.split():
                f.write(f"\n### {q} {open(f'/proc/{q}/cmdline').read()[-150:]!r}\n".encode()); f.flush()
                subprocess.run(["gdb", "-p", q, "-batch", "-ex", "handle SIG64 nostop noprint pass", "-ex", "thread apply all bt 40"], stdout=f, stderr=subprocess.DEVNULL, env=os.environ, timeout=60)
        try: os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError: pass
        p.wait()
    shutil.rmtree(d, ignore_errors=True); r = re.search(r"^RESULT \S+ (run .*) [\d.]+$", open(log, errors="replace").read(), re.M)
    if code == 0: os.remove(log)
    return f"{code} {r[1] if r else 'no result'}"


busy = [subprocess.Popen([S + "/python/python", "-c", "while 1: pass"]) for _ in range(load)]
try:
    with cf.ThreadPoolExecutor(int(os.environ.get("JOBS", 3))) as ex: c = collections.Counter(ex.map(one, range(times)))
finally:
    for b in busy: b.kill()
for k, v in c.most_common(): print(f"{tag} {part}.{test} load {load}: {v} of {times}: {k}", flush=True)
