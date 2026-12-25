"""gc.collect() when the addresses that remain are few: gclimit.py N, with N MB more than now. CPython collects; 7234f46 collected nothing (N < 300) or crashed (320 to 410)."""
import gc, resource, re, sys
def vms(): return int(re.search(r"VmSize:\s+(\d+)", open("/proc/self/status").read())[1]) << 10
gc.disable()
keep = [[i] for i in range(3_000_000)]
class C: pass
for _ in range(1000): c = C(); c.me = c
del c
extra = int(sys.argv[1]) << 20
resource.setrlimit(resource.RLIMIT_AS, (vms() + extra, resource.getrlimit(resource.RLIMIT_AS)[1]))
print("addresses", vms() >> 20, "MB, limit", extra >> 20, "MB more", flush=True)
try: print("collected", gc.collect(), flush=True)
except MemoryError: print("MemoryError", flush=True)
print("alive", len(keep))
