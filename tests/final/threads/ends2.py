# The same with threads that wait in the system (without the turn) and end in a varied order.
import sys, threading, time, os, random
stop = time.monotonic() + float(sys.argv[1]); random.seed(int(sys.argv[2]))
def conn(r): os.read(r, 1); os.close(r)
live = []
while time.monotonic() < stop:
    while len(live) < 12:
        r, w = os.pipe(); t = threading.Thread(target=conn, args=(r,)); t.start(); live.append((t, w))
    random.shuffle(live)
    for _ in range(random.randrange(1, 9)): t, w = live.pop(); os.write(w, b"x"); os.close(w)
for t, w in live: os.write(w, b"x"); t.join()
print("done")
