# C code holds many objects, and the limit of addresses is a little above what the process has: cycles of 10 KB, ten times what is left, must end in time.
# With less room than here the search of the collector finds no place: README, known limits.
import gc, resource, subprocess, sys
import tight

def run(n, left):
    h = tight.Holder(n)
    for i in range(n): h[i] = [i]
    gc.collect()
    with open("/proc/self/statm") as f: size = int(f.read().split()[0]) * resource.getpagesize()
    resource.setrlimit(resource.RLIMIT_AS, (size + (left << 20),) * 2)
    class A: pass
    for i in range(left * 1000):
        a = A(); a.me = a; a.b = bytes(10000)
    print(n, left, i + 1, sum(x[0] for x in h) == n * (n - 1) // 2)

if len(sys.argv) > 1: run(*map(int, sys.argv[1:]))
elif sys.platform == "linux":
    for n, left in (0, 30), (20000, 30), (50000, 40), (100000, 60), (200000, 80):
        p = subprocess.run([sys.executable, __file__, str(n), str(left)], capture_output=True, text=True); print(p.returncode, p.stdout, p.stderr)
