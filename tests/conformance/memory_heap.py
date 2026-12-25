# A big heap under a limit of addresses (RLIMIT_AS): the garbage of cycles is found before the memory ends, and the program ends well with a daemon thread.
import os
import re
import resource
import sys
import threading
import time

MB = 1 << 20
KIND = resource.RLIMIT_AS
MOST = resource.getrlimit(KIND)[1]


def now():
    return int(re.search(r"VmSize:\s+(\d+)", open("/proc/self/status").read())[1]) << 10


class Rec:
    def __init__(self, i):
        self.id = i
        self.name = "name %d" % i
        self.vals = {"a": i, "b": str(i), "c": [i, i + 1]}


def cycle():
    first = Rec(0)
    first.all = [Rec(i) for i in range(330)]
    for r in first.all:
        r.first = first


def child(what):
    sys.stdout.flush()
    pid = os.fork()
    if not pid:
        return True
    print(what, os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1]), flush=True)


heap = [Rec(i) for i in range(150_000)]
for thread in False, True:
    if child("cycles, a thread for each" if thread else "cycles"):
        resource.setrlimit(KIND, (now() + 240 * MB, MOST))
        for i in range(1500):
            if thread:
                # a stack may find no place while that of the thread before is still there, for CPython too
                while True:
                    try:
                        t = threading.Thread(target=cycle)
                        t.start()
                        break
                    except RuntimeError:
                        time.sleep(0.01)
                t.join()
            else:
                cycle()
        sys.exit(0)
if child("the end, with a daemon thread"):
    threading.Thread(target=threading.Event().wait, daemon=True).start()
    resource.setrlimit(KIND, (now() + 80 * MB, MOST))
    sys.exit(0)
