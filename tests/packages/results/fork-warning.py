import os, threading, warnings, faulthandler
# os.fork() with other threads: its DeprecationWarning, when warnings are errors, must not come out of fork(): the child is there already
def f(when):
    for a in "always", "error":
        with warnings.catch_warnings(record=True) as w:
            warnings.simplefilter(a)
            try:
                p = os.fork()
                if p == 0: os._exit(0)
                os.waitpid(p, 0); r = "pid returned"
            except DeprecationWarning: r = "raised, and the pid is lost"; os.wait()
        print(f"{when}, {a}: {len(w)} warning, {r}")
f("alone"); e = threading.Event(); t = threading.Thread(target=e.wait); t.start(); f("a thread"); e.set(); t.join(); f("thread ended")
faulthandler.dump_traceback_later(60); f("dump_traceback_later")
