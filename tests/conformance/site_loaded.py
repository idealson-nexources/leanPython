# `site` is loaded before the program, whatever there is to find: a program may look for it in sys.modules, or change it, without importing it.
import os, subprocess, sys, tempfile

LOOK = """import sys
print("site" in sys.modules, "sitecustomize" in sys.modules and "own" in vars(sys.modules["sitecustomize"]), sys.flags.no_site)
m = sys.modules.get("site")
print(m and (m.ENABLE_USER_SITE, callable(m.main), m.__spec__.name))
"""
with tempfile.TemporaryDirectory() as home:
    env = {"HOME": home, "PATH": os.defpath}
    name = os.path.join(home, "look.py")
    with open(name, "w") as f:
        f.write(LOOK)
    for args in [[name], ["-s", name], ["-I", name], ["-S", name], ["-c", LOOK]]:
        r = subprocess.run([sys.executable, *args], env=env, capture_output=True, text=True, cwd=home)
        print(args[0] if len(args) > 1 else "file", r.returncode, r.stdout.split("\n"), r.stderr)
    # the module of the user's own changes is run, too
    with open(os.path.join(home, "sitecustomize.py"), "w") as f:
        f.write("own = 1\nprint('customized')\n")
    r = subprocess.run([sys.executable, name], env=env | {"PYTHONPATH": home}, capture_output=True, text=True, cwd=home)
    print("own", r.returncode, r.stdout.split("\n"), r.stderr)
