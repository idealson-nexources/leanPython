"""Threads that wait for different locks: a release wakes one that waits for this lock, and none is forgotten."""
import _queue, queue, random, threading, time


def together(functions):
    threads = [threading.Thread(target=f, daemon=True) for f in functions]
    for t in threads: t.start()
    for t in threads: t.join(60)
    print("ended", not any(t.is_alive() for t in threads))


for make in _queue.SimpleQueue, queue.Queue, lambda: queue.Queue(3):
    q, got, left = make(), [], [3]

    def put(k):
        for i in range(1000): q.put((k, i))
        left[0] -= 1
        if not left[0]:
            for _ in range(3): q.put(None)

    def get():
        while (x := q.get()) is not None: got.append(x)

    together([get] * 3 + [lambda k=k: put(k) for k in range(3)])
    print(len(got), len(set(got)))

# some give up, and must not keep the turn of another
lock, count = threading.Lock(), [0]


def limited():
    r = random.Random()
    for _ in range(200):
        if lock.acquire(timeout=r.random() * 0.0005):
            if r.random() < .3: time.sleep(0.00002)
            lock.release()
    for _ in range(50):
        with lock: count[0] += 1


together([limited] * 8)
print(count)

# the main thread waits for one lock, by `join`, while others go through many
locks = [threading.RLock() for _ in range(5)]
total = [0] * 5


def ring(k):
    for i in range(500):
        j = (i + k) % 5
        with locks[j]: total[j] += 1


together([lambda k=k: ring(k) for k in range(6)])
print(total)

barrier, few, out = threading.Barrier(6), threading.BoundedSemaphore(2), []


def rounds():
    for _ in range(50):
        with few: out.append(1)
        barrier.wait(30)


together([rounds] * 6)
print(len(out))

# released from another thread, with several that wait
gate, passed = threading.Lock(), []
gate.acquire()


def wait(k):
    gate.acquire()
    passed.append(k)
    gate.release()


threads = [threading.Thread(target=wait, args=(k,)) for k in range(5)]
for t in threads: t.start()
time.sleep(0.05)
threading.Thread(target=gate.release).start()
for t in threads: t.join(30)
print(sorted(passed))
