# A process copied while other threads run: the child has only one, and must not wait for what the others held.
# The threads wake up at any time: some do so at the very moment of a copy (2 of 100, on a machine with 4 processors).
# An interpreter with the fault waits for ever in 13 runs of 15, with 4 processors and 15 to 37 programs that want them; never tried on a calm machine.
# A whole run takes 10 s then, and up to a minute when 45 programs want them: what is cut before the end tells nothing.
import os
import random
import signal
import subprocess
import threading
import time
import warnings

warnings.simplefilter("ignore")
stop = False


def wake():
    while not stop:
        time.sleep(random.random() * 0.002)


def births():
    while not stop:
        t = threading.Thread(target=int)
        t.start()
        t.join()


def child(k):
    os.stat("/")
    if k % 8 == 0:
        done = []
        ts = [threading.Thread(target=done.append, args=(i,)) for i in range(3)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        return 7 if sorted(done) == [0, 1, 2] else 8
    return 7


def end(pid):
    limit = time.monotonic() + 20
    while time.monotonic() < limit:
        p, status = os.waitpid(pid, os.WNOHANG)
        if p:
            return os.waitstatus_to_exitcode(status)
        time.sleep(0.001)
    os.kill(pid, signal.SIGKILL)
    os.waitpid(pid, 0)
    return "waits for ever"


threads = [threading.Thread(target=wake) for _ in range(16)] + [threading.Thread(target=births)]
for t in threads:
    t.start()
ends = set()
for k in range(300):
    pid = os.fork()
    if pid == 0:
        try:
            r = child(k)
        except BaseException:
            r = 9
        os._exit(r)
    ends.add(end(pid))
    if ends != {7}:
        break
print("fork", ends)
print("subprocess", {subprocess.run(["/bin/true"]).returncode for _ in range(50)})
print("preexec_fn", {subprocess.run(["/bin/true"], preexec_fn=int).returncode for _ in range(50)})
stop = True
for t in threads:
    t.join()
print(threading.active_count())
