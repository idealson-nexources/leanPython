# test_capi.test_misc, test_trashcan_python_class2: 2**20 instances of a class derived in Python from a list type of C, one in the other.
# deep-lists.py [N [KIND]]: seconds to make them and to drop them, and the most memory. With `ulimit -v 1100000` it ended here with SIGSEGV: the room for a node was not there.
import sys, time
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2 ** 20
kind = sys.argv[2] if len(sys.argv) > 2 else "MyList"
if kind == "list": base = list
else:
    import _testcapi; base = _testcapi.MyList
class P(base):
    num = 0
    def __init__(self, *a): P.num += 1; super().__init__(*a)
    def __del__(self): P.num -= 1
for turn in range(2):
    t = time.time(); L = None
    for i in range(N): L = P((L,)); L.attr = i
    u = time.time(); del L; v = time.time()
    print(kind, N, "make %.1f s, drop %.1f s, left %d" % (u - t, v - u, P.num), [l.split()[1] for l in open("/proc/self/status") if l.startswith("VmPeak")][0], "kB", flush=True)
