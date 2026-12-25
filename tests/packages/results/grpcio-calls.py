import ctypes, collections, gc, re, sys, time
from concurrent import futures
import grpc
KIND, PARTS, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
class Info(ctypes.Structure): _fields_ = [(n, ctypes.c_size_t) for n in "arena ordblks smblks hblks hblkhd usmblks fsmblks uordblks fordblks keepcost".split()]
info = ctypes.CDLL(None).mallinfo2; info.restype = Info
def mem():
    """KB in glibc's heaps ([heap] and its 64 MB arenas) and in the other private memory."""
    heap = other = 0; name = ""
    for l in open("/proc/self/smaps"):
        m = re.match(r"([0-9a-f]+)-([0-9a-f]+) (\S+) \S+ \S+ (\d+) *(.*)", l)
        if m: start, end, inode, name = int(m[1], 16), int(m[2], 16), int(m[4]), m[5].strip()
        elif l.startswith("Rss:") and not inode:
            k = int(l.split()[1])
            if name == "[heap]" or start % (64 << 20) == 0 and end - start < 64 << 20: heap += k
            else: other += k
    i = info(); return heap, other, (i.uordblks + i.hblkhd) // 1024, i.fordblks // 1024
sv = grpc.server(futures.ThreadPoolExecutor(2)); sv.add_generic_rpc_handlers((grpc.method_handlers_generic_handler("s", {"e": grpc.unary_unary_rpc_method_handler(lambda r, c: r)}),))
port = sv.add_insecure_port("127.0.0.1:0"); sv.start(); ch = grpc.insecure_channel("127.0.0.1:%d" % port); call = ch.unary_unary("/s/e")
if KIND == "meta": f = lambda: call(b"abc", metadata=(("a", "b"),))
elif KIND == "plain": f = lambda: call(b"abc")
elif KIND == "keep": kept = collections.deque(maxlen=1000); f = lambda: kept.append(call(b"abc", metadata=(("a", "b"),)))
m = []
for p in range(PARTS + 1):
    for _ in range(N): f()
    gc.collect(); m.append(mem())
    if p % 5 == 0: print(KIND, (p + 1) * N, "calls, KB:", *m[-1], flush=True)
h = PARTS // 2; print(KIND, "second half, bytes a call: glibc", round((m[-1][0] - m[h][0]) * 1024 / N / (PARTS - h), 1), "other", round((m[-1][1] - m[h][1]) * 1024 / N / (PARTS - h), 1), "glibc in use", round((m[-1][2] - m[h][2]) * 1024 / N / (PARTS - h), 1), "glibc free", round((m[-1][3] - m[h][3]) * 1024 / N / (PARTS - h), 1))
import os; os._exit(0)
