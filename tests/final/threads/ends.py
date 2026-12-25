# Threads that end while others begin: the place of the first ones is taken before the C library ends them.
import sys, threading, time
stop = time.monotonic() + float(sys.argv[1])
def short(): return [bytearray(100) for _ in range(5)]
def starts():
    while time.monotonic() < stop:
        ts = [threading.Thread(target=short) for _ in range(8)]
        for t in ts: t.start()
        for t in ts: t.join()
ts = [threading.Thread(target=starts) for _ in range(6)]
for t in ts: t.start()
for t in ts: t.join()
print("done")
