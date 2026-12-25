# The same programs as gc_frames_*.py, each collection of which is compared with a search of everything that does not look at the running frames
# (LEANPYTHON_GCCHECK): the process ends with 99 where the two do not find the same garbage. Nothing of the kind in CPython.
import os, pathlib, subprocess, sys
here = pathlib.Path(__file__).resolve().parent
for name in "rebound", "ended", "generator", "threads", "finalizer":
    p = here / f"gc_frames_{name}.py"
    r = subprocess.run([sys.executable, p], env={**os.environ, "LEANPYTHON_GCCHECK": "1"}, capture_output=True, text=True)
    print(name, r.returncode, r.stdout == p.with_suffix(".out").read_text(), repr(r.stderr[-300:]))
