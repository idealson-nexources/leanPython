# `sys.exit` in a module of the start, while a sub-interpreter is made, ends the program
import os, subprocess, sys, tempfile

SITE = """
import os, sys
if "SECOND" in os.environ:
    import atexit
    atexit.register(print, "atexit of the new one")
    print("starts")
    exec(os.environ["SECOND"])
"""
MAIN = """
import atexit, os, sys, threading
import _xxsubinterpreters as interpreters
class D:
    def __del__(self): print("the end of an object")
d = D()
atexit.register(print, "atexit of the first one")
os.environ["SECOND"] = sys.argv[1]
def go():
    try: print("made", type(interpreters.create()).__name__)
    except RuntimeError as e: print(e)
    finally: print("goes on")
if sys.argv[2:]:
    t = threading.Thread(target=go); t.start(); t.join()
else: go()
"""
with tempfile.TemporaryDirectory() as d:
    with open(os.path.join(d, "sitecustomize.py"), "w") as f: f.write(SITE)
    for args in ["sys.exit(4)"], ["sys.exit(4)", "thread"], ["sys.exit()"], ["sys.exit('a text')"], ["sys.exit(True)"], ["raise SystemExit((1, 2))"], ["sys.exit(-1)"], ["pass"]:
        r = subprocess.run([sys.executable, "-c", MAIN, *args], env={**os.environ, "PYTHONPATH": d}, capture_output=True, text=True)
        print(args, r.returncode, r.stdout.splitlines(), r.stderr.splitlines())
