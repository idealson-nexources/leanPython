# What ends with the program, and in which order: the cycles that nothing reaches, then what the modules hold. What a thread that goes on (a daemon) holds
# does not end.
import subprocess, sys

COMMON = """
import sys, threading, time, types
class R:
    def __init__(self, name): self.name = name
    def __del__(self): sys.__stdout__ and print("del", self.name)
m = types.ModuleType("m"); sys.modules["m"] = m; m.a = R("in a module")
"""
def run(title, text):
    p = subprocess.run([sys.executable, "-c", COMMON + text], capture_output=True, text=True, timeout=50)
    print(f"-- {title}: {p.returncode}\n{p.stdout}{p.stderr}", end="")

run("no thread", """
r = R("global")
c = [R("cycle")]; c[0].me = c[0]; del c
print("end")
""")
run("a private name", """
b = R("public"); _a = R("private")
print("end")
""")
DAEMON = """
r = R("global")
c = [R("cycle")]; c[0].me = c[0]; del c
ready = threading.Event()
def f(x):
    y = R("local of the daemon")
    ready.set(); threading.Event().wait()
def g(x): ready.set(); threading.Event().wait()
"""
run("a daemon, which knows the globals", DAEMON + """
threading.Thread(target=f, args=(R("argument"),), daemon=True).start()
ready.wait(); print("end")
""")
run("a daemon with other globals", DAEMON + """
g = types.FunctionType(g.__code__, {"threading": threading, "ready": ready})
threading.Thread(target=g, args=(R("argument"),), daemon=True).start()
ready.wait(); print("end")
""")
run("a daemon that knows nothing of them", """
r = R("global"); r.of = sys
threading.Thread(target=time.sleep, args=(100,), daemon=True).start()
print("end")
""")
run("a daemon that would go on", """
class Slow:
    def __del__(self): time.sleep(.3); print("slow end")
s = Slow()
def f():
    while True:
        time.sleep(.01); print(end="")
        if sys.is_finalizing(): print("still there")
threading.Thread(target=f, daemon=True).start()
time.sleep(.05); print("end")
""")
run("an event loop in a daemon", """
import asyncio
loop = asyncio.new_event_loop()
threading.Thread(target=loop.run_forever, daemon=True).start()
async def f(): return 3
print(asyncio.run_coroutine_threadsafe(f(), loop).result()); print("end")
""")
run("one that ended", """
def f(x): pass
t = threading.Thread(target=f, args=(R("argument"),)); t.start(); t.join()
r = R("global"); print("end")
""")
