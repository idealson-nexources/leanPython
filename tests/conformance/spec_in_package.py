# `__spec__` read while a package runs, by the package and by what it holds
import os, subprocess, sys, tempfile
d = os.path.realpath(tempfile.mkdtemp())
for p in "q", "q/s": os.mkdir(f"{d}/{p}")
for f in "q/__init__", "q/s/__init__", "q/s/m", "q/t":
    with open(f"{d}/{f}.py", "w") as o: o.write("print(__name__, __spec__.name, __spec__.parent, __loader__ is __spec__.loader, __package__, __spec__.cached is not None)\n")
with open(d + "/q/u.py", "w") as o: o.write("print(__spec__ is not None)\n")
for c in "import q.s.m", "from q.s.m import os as x", "import q\nimport q.s.m", "import q.t, q.u", "from q import t, s", "import importlib; importlib.import_module('q.s.m')":
    r = subprocess.run([sys.executable, "-c", c], cwd=d, capture_output=True, text=True); print(c); print(r.stdout, r.stderr.replace(d, "D").strip().split("\n")[-1])
