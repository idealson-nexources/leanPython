#!/usr/bin/env python3
"""Run the same programs many times, to find the faults that come once in fifty.

    repeat.py OUT PYTHON LIST [--jobs N] [--times N] [NAME ...]

LIST: one line a program, `name | times | seconds | command`, run by bash in a new folder; $PY is PYTHON, $H the folder of this file, $S that of the sources of packages.
Compared from one run to the next: the status (a signal counts) and what is printed; of a test suite, which tests failed. After its seconds a program gets
SIGABRT, and faulthandler prints where each thread is (state `time`); after a crash, gdb says where in C (OUT/NAME/N.gdb). Results: OUT/table, one line for each state
of each program, with its runs; OUT/NAME/N.txt: the output of the runs that are not like the most frequent one, and of the first."""
import argparse, collections, concurrent.futures as cf, glob, os, re, shutil, signal, subprocess, sys, time

a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
for n in ("out", "python", "list"): a.add_argument(n)
a.add_argument("names", nargs="*")
a.add_argument("--jobs", type=int, default=3)
a.add_argument("--times", type=int)
a = a.parse_args()
H, OUT = os.path.dirname(os.path.abspath(__file__)), os.path.abspath(a.out)
PY = os.path.join(os.path.abspath(os.path.dirname(a.python)), os.path.basename(a.python))  # not resolved: it is that of an environment
ENV = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON_LIB", "LEANPYTHON_REPL"))} | {"PY": PY, "H": H, "PYTHONFAULTHANDLER": "1", "PYTHONDONTWRITEBYTECODE": "1", "PYTHONUNBUFFERED": "1"}
BAD = re.compile(r"^(?:FAILED|FAIL:|ERROR:?) +(.*?)(?: - .*)?$", re.M)


def state(status, text):
    """What must be the same in each run."""
    crash = sorted(set(re.findall(r"^(?:Fatal Python error: .*|INTERNAL PANIC.*|PANIC.*|.*Segmentation fault.*|.*Assertion .* failed.*)$", text, re.M)))
    if re.search(r"^(Ran \d+ tests|=+ .*(passed|failed|error).* in )|^\d+ (passed|failed)", text, re.M):
        n = re.findall(r"\d+ (?:passed|failed|errors?|skipped)|Ran \d+ tests|skipped=\d+", text)
        return f"status {status}; {' '.join(n[-5:])}; {'; '.join(sorted(set(BAD.findall(text))))}{crash or ''}"
    return f"status {status}; " + " / ".join(l for l in text.split("\n") if l and not l.startswith("#"))[:3000] + (f" {crash}" if crash else "")


def one(name, k, seconds, command):
    d = f"{OUT}/{name}"; box = f"{d}/box{k}"; shutil.rmtree(box, ignore_errors=True); os.makedirs(box); log = f"{d}/{k}.txt"; t = time.time()
    with open(log, "wb") as h:
        p = subprocess.Popen(["bash", "-c", "ulimit -c unlimited; " + command], cwd=box, env=ENV | {"TMPDIR": box}, stdin=subprocess.DEVNULL, stdout=h, stderr=subprocess.STDOUT, start_new_session=True)
        try: status = p.wait(seconds)
        except subprocess.TimeoutExpired:
            status = "time"; mine = [int(x) for x in subprocess.run(["ps", "-o", "pid=", "-s", str(p.pid)], capture_output=True, text=True).stdout.split() if int(x) != p.pid] or [p.pid]
            with open(f"{d}/{k}.ps", "w") as g: subprocess.run(["ps", "-L", "-o", "pid,ppid,lwp,stat,wchan:20,args", "-s", str(p.pid)], stdout=g)
            for x in mine:
                try:
                    if b"ython" in open(f"/proc/{x}/cmdline", "rb").read(): os.kill(x, signal.SIGABRT)
                except OSError: pass
            time.sleep(8)
        try: os.killpg(p.pid, 9)
        except ProcessLookupError: pass
        p.wait()
    with open(f"{d}/{k}.gdb", "w") as g:
        for c in glob.glob(f"{box}/**/core*", recursive=True):
            if os.path.isfile(c) and open(c, "rb").read(4) == b"\x7fELF": subprocess.run(["gdb", "-batch", "-ex", "info threads", "-ex", "bt 40", "-ex", "thread apply all bt 12", os.path.realpath(PY), c], stdout=g, stderr=g, stdin=subprocess.DEVNULL)
    if not os.path.getsize(f"{d}/{k}.gdb"): os.remove(f"{d}/{k}.gdb")
    shutil.rmtree(box, ignore_errors=True)
    return state(status, open(log, errors="replace").read()), time.time() - t


# What the one who started us ignores, the programs and their children would ignore too: SIGHUP with nohup, SIGINT and SIGQUIT behind the & of a script; tests of uvloop wait for a child that these end
for x in signal.SIGHUP, signal.SIGQUIT: signal.signal(x, signal.SIG_DFL)
signal.signal(signal.SIGINT, signal.default_int_handler)
jobs = []
for l in open(a.list):
    if l.strip() and l[0] != "#":
        name, times, seconds, command = (x.strip() for x in l.split("|", 3))
        if not a.names or name in a.names: jobs.append((name, a.times or int(times), float(seconds), command))
os.makedirs(OUT, exist_ok=True); all_same = True
with cf.ThreadPoolExecutor(a.jobs) as pool:
    todo = [(name, times, [pool.submit(one, name, k, s, c) for k in range(times)]) for name, times, s, c in jobs]
    for name, times, fs in todo:
        states = collections.defaultdict(list); took = []
        for k, f in enumerate(fs): s, t = f.result(); states[s].append(k); took.append(t)
        order = sorted(states.items(), key=lambda x: -len(x[1]))
        with open(f"{OUT}/table", "a") as h:
            for s, ks in order:
                line = f"{name} | {len(ks)} of {times} | {'as most' if s is order[0][0] else 'OTHER, runs ' + ' '.join(map(str, ks[:20]))} | {min(took):.0f} to {max(took):.0f} s | {s}"
                h.write(line + "\n"); print(line[:400], flush=True)
        for k in order[0][1][1:]:
            if os.path.exists(f"{OUT}/{name}/{k}.txt") and not os.path.exists(f"{OUT}/{name}/{k}.gdb"): os.remove(f"{OUT}/{name}/{k}.txt")
        all_same &= len(order) == 1
sys.exit(not all_same)
