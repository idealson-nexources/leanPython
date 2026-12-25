# spawn.py WAY TURNS EVERY: does the memory grow with each child? One way alone, so that the way that grows names the cause
import gc, os, subprocess, sys, threading
def rss(): return {l.split(":")[0]: int(l.split()[1]) for l in open("/proc/self/status") if l.startswith("Rss")}
def capture(): return subprocess.run(["/bin/true"], capture_output=True)
def run(): return subprocess.run(["/bin/true"])
def spawn(): return os.waitpid(os.posix_spawn("/bin/true", ["true"], {}), 0)
def thread(): t = threading.Thread(target=int); t.start(); t.join(); return t
way, turns, every = globals()[sys.argv[1]], int(sys.argv[2]), int(sys.argv[3])
try:
    import ctypes
    class Info(ctypes.Structure): _fields_ = [(n, ctypes.c_size_t) for n in "arena ordblks smblks hblks hblkhd usmblks fsmblks uordblks fordblks keepcost".split()]
    info = ctypes.CDLL(None).mallinfo2; info.restype = Info
    def used(): i = info(); return (i.uordblks + i.hblkhd) // 1024
except Exception: used = lambda: -1
print("way turns own-KB file-KB glibc-KB objects", flush=True)
for n in range(0, turns + 1, every):
    if n:
        for _ in range(every): way()
    gc.collect(); r = rss(); print(sys.argv[1], n, r["RssAnon"], r["RssFile"], used(), len(gc.get_objects()), flush=True)
