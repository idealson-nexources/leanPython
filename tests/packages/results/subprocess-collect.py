# subprocess-collect.py KIND EVERY TOTAL: memory (KB) of TOTAL turns, with gc.collect() after each EVERY. comm2 (communicate() with two pipes) grows for 50, not for 10, nor without collecting.
import gc, sys, time, os, subprocess, threading
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
kind, every, total = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
def fork():
    p = os.fork()
    if p == 0: os._exit(0)
    os.waitpid(p, 0)
def spawn(): os.waitpid(os.posix_spawn("/bin/true", ["true"], {}), 0)
f = {"run": lambda: subprocess.run(["/bin/true"]), "cap": lambda: subprocess.run(["echo", "a"], capture_output=True), "fork": fork, "spawn": spawn}
import selectors, io
def pipe(): a, b = os.pipe(); os.close(a); os.close(b)
def fobj(): a, b = os.pipe(); f = io.open(a, "rb", -1); f.close(); os.close(b)
def poll():
    a, b = os.pipe()
    with selectors.PollSelector() as s: s.register(a, 1); os.close(b); s.select(1); s.unregister(a)
    os.close(a)
def out(): p = subprocess.Popen(["echo", "a"], stdout=-1); p.stdout.read(); p.stdout.close(); p.wait()
def nout(): p = subprocess.Popen(["echo", "a"], stdout=-1); p.stdout.close(); p.wait()
def dev(): subprocess.run(["true"], stdout=-3)
def read(): a, b = os.pipe(); os.write(b, b"a"); os.close(b); f = io.open(a, "rb", -1); f.read(); f.close()
def osread(): a, b = os.pipe(); os.write(b, b"a"); os.close(b); os.read(a, 32768); os.close(a)
def comm():
    p = subprocess.Popen(["echo", "a"], stdout=-1); p.communicate()
def comm2():
    p = subprocess.Popen(["echo", "a"], stdout=-1, stderr=-1); p.communicate()
def two():
    a, b = os.pipe(); c, d = os.pipe(); os.write(b, b"a"); os.close(b); os.close(d); x, y = io.open(a, "rb", -1), io.open(c, "rb", -1)
    with selectors.PollSelector() as s:
        s.register(x, 1); s.register(y, 1)
        while s.get_map():
            for k, e in s.select(1):
                if not os.read(k.fd, 32768): s.unregister(k.fileobj); k.fileobj.close()
if kind not in f: f[kind] = globals()[kind]
f = f[kind]
m = []
for i in range(total + 1):
    if i % (total // 10) == 0: m.append(rss())
    f()
    if i % every == 0: gc.collect()
print(kind, "collect every", every, m)
