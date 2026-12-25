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

    # what it raises stops the start, an exit too, but not an `Exception`; the frames of the library are not the same
    def run(what, *args, **more):
        r = subprocess.run([sys.executable, *args], env=env | {"PYTHONPATH": home} | more, capture_output=True, text=True, cwd=home)
        print(what, r.returncode, r.stdout.split("\n"))
        for l in r.stderr.replace(home, "HOME").splitlines():
            if not l.startswith("    ") and "<frozen" not in l and "site.py" not in l: print("   ", l)
    for custom in "sitecustomize", "usercustomize":
        for text in "sys.exit(4)", "sys.exit()", "sys.exit('text')", "raise KeyboardInterrupt", "raise BaseException('x')", "1/0", "import nothing_here":
            with open(os.path.join(home, custom + ".py"), "w") as f: f.write("import sys, atexit; atexit.register(print, 'at exit')\nprint('begins')\n" + text)
            run(f"{custom} {text}", "-c", "print('ran')")
        os.remove(os.path.join(home, custom + ".py"))
    # an interpreter that the program makes
    with open(os.path.join(home, "sitecustomize.py"), "w") as f:
        f.write("import _xxsubinterpreters as i\nif i.get_current() != i.get_main(): raise KeyboardInterrupt('there')")
    run("another", "-c", "import _xxsubinterpreters as i\ntry: i.create()\nexcept RuntimeError as e: print(e)")
    os.remove(os.path.join(home, "sitecustomize.py"))
    # a file named as a module that CPython has in itself is not taken for it
    kept = "abc", "io", "_collections_abc", "_sitebuiltins", "genericpath", "posixpath", "ntpath", "os", "site", "stat", "codecs", "runpy"
    for n in kept:
        with open(os.path.join(home, n + ".py"), "w") as f: f.write(f"print('own {n}')")
    run("kept names", "-c", f"import {', '.join(kept)}; print('ran')")
    run("kept names, a module", "-m", "look")
