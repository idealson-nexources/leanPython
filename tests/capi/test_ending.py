import atexit, subprocess, sys, threading, time
from ending import *

if len(sys.argv) == 1:
    for how in "plain", "thread", "text", "ex", "hook", "badhook", "nohook", "audit", "auditrt", "inspect":
        r = subprocess.run([sys.executable] + (["-i"] if how == "inspect" else []) + [__file__, how], stdin=subprocess.DEVNULL, capture_output=True, text=True)
        print("==", how, r.returncode); print(r.stdout + r.stderr.replace(">>> ", ""), end="")
    sys.exit()

atexit.register(lambda: print("atexit"))
class A:
    def __del__(self): print("del")
def work(): time.sleep(.1); print("thread done")
how = sys.argv[1]
def run():
    a = A()
    if how == "thread": threading.Thread(target=work).start()
    if how == "ex": ex(3)
    if how == "hook":
        def h(*a): print("hook", a[1]); raise SystemExit(5)
        sys.excepthook = h; pr(ValueError("v"), 1)
    if how == "badhook":
        def h(*a): raise KeyError(5)
        sys.excepthook = h; pr(ValueError("v"), 0); print(hasattr(sys, "last_exc"))
    if how == "nohook": del sys.excepthook; pr(ValueError("v"), 1); print(sys.last_exc)
    if how == "audit":
        sys.addaudithook(lambda e, a: print("audit", e, len(a)) if e == "sys.excepthook" else None); pr(ValueError("v"), 1)
    if how == "auditrt":
        def f(e, a):
            if e == "sys.excepthook": raise RuntimeError("no")
        sys.addaudithook(f); pr(ValueError("v"), 1); print("after")
    pr(SystemExit(4) if how != "text" else SystemExit("a text"), 1)
run()
