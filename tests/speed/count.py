"""Instructions, counted by valgrind: what speed.py and compare.py share, and where files go."""
import collections, math, os, pathlib, re, shutil, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[1]
# results, temporary files, and the packages that two steps of speed.py need
DIR = pathlib.Path(os.environ.get("SPEED_DIR", REPO / ".lake/speed")).absolute()
TMP = DIR / "tmp"; TMP.mkdir(parents=True, exist_ok=True)
PROGRAMS = str(HERE / "programs.py")
APART = str(HERE / "apart.py")
# nothing of the shell's settings may reach the programs
ENV = {k: v for k, v in os.environ.items() if not k.startswith(("LEANPYTHON", "PYTHON", "MIMALLOC", "PIP_"))} | {"PYTHONHASHSEED": "0"}


def binary(name):
    f = shutil.which(name)
    if not f: sys.exit(f"no such program: {name}")
    # not resolved: Python finds its library from the name by which it is called
    return os.path.abspath(f)


def geo(x):
    return math.exp(sum(map(math.log, x)) / len(x))


def collected(cmd, env=None):
    """instructions of one process"""
    e = subprocess.run([binary("valgrind"), "--tool=callgrind", "--callgrind-out-file=/dev/null", *cmd], env=ENV | (env or {}), capture_output=True, text=True)
    m = re.search(r"Collected : (\d+)", e.stderr)
    if e.returncode or not m: raise SystemExit(f"{cmd}\n{e.stderr[-1500:]}")
    return int(m[1])


def programs(b, *want, file=PROGRAMS):
    """instructions of the programs of programs.py, or of apart.py: each runs in a child process, less a child that does nothing"""
    with tempfile.TemporaryDirectory(dir=TMP) as d:
        p = subprocess.run([binary("valgrind"), "--tool=callgrind", f"--log-file={d}/log.%p", "--callgrind-out-file=/dev/null", b, file, *want], env=ENV, capture_output=True, text=True)
        if p.returncode: raise SystemExit(p.stderr[-1500:])
        rows = [l.split() for l in p.stdout.splitlines()]
        used = collections.Counter(x for r in rows for x in r[1:])
        n = lambda x: int(re.search(r"Collected : (\d+)", open(f"{d}/log.{x}").read())[1])
        res = {r[0]: n(r[2]) - n(r[1]) for r in rows if used[r[1]] == used[r[2]] == 1}
    # the number of a process may be used twice while the machine is busy: its two records are then mixed, so again
    lost = [r[0] for r in rows if r[0] not in res]
    return res | (programs(b, *lost, file=file) if lost else {})
