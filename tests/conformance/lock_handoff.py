"""A lock that a thread takes again as soon as it released it goes to those that wait, too; whoever gives up, it is not lost, and two never have it."""
import _thread, ctypes, os, random, signal, subprocess, sys, threading, time

NAP = 0.001


def taker(lock, stop, inside):
    """Takes the lock again and again."""
    while not stop.is_set():
        with lock:
            inside.append(1)
            assert len(inside) == 1
            time.sleep(NAP)
            inside.pop()


def use(lock, inside, nap=0):
    """What is done with the lock: nobody else is there."""
    inside.append(1)
    assert len(inside) == 1, "two have it"
    if nap: time.sleep(nap)
    inside.pop()


def free(lock):
    """Can a thread have it now?"""
    if not lock.acquire(timeout=30): return False
    lock.release()
    return True


def beside(lock, *functions, count=1):
    """The functions run in threads while another one takes the lock again and again."""
    stop, inside, failed = threading.Event(), [], []

    def run(f):
        try: f(lock, inside)
        except BaseException as e: failed.append(repr(e))

    first = threading.Thread(target=run, args=(lambda l, i: taker(l, stop, i),), daemon=True)
    threads = [threading.Thread(target=run, args=(f,), daemon=True) for f in functions for _ in range(count)]
    first.start()
    for t in threads: t.start()
    for t in threads: t.join(60)
    late = sum(t.is_alive() for t in threads)
    stop.set()
    first.join(60)
    print("late", late, "failed", failed, "free", free(lock))


def served(lock, inside):
    for _ in range(20):
        with lock: use(lock, inside, NAP)


for make in threading.Lock, threading.RLock, threading._PyRLock, threading.Condition:
    beside(make(), served, count=4)

# the main thread waits like the others
lock, stop, inside = threading.Lock(), threading.Event(), []
t = threading.Thread(target=taker, args=(lock, stop, inside)); t.start()
for _ in range(20):
    with lock: use(lock, inside)
stop.set(); t.join()
print("main thread served", free(lock))


# time limits that end at any moment
def limited(lock, inside):
    r = random.Random()
    for _ in range(200):
        if lock.acquire(timeout=r.random() * 0.004):
            use(lock, inside)
            lock.release()


beside(threading.Lock(), limited, served, count=3)
beside(threading.RLock(), limited, served, count=3)


# without waiting: true means that nobody has it
def tried(lock, inside):
    for i in range(3000):
        if lock.acquire(False):
            use(lock, inside)
            lock.release()
        if not i % 100: time.sleep(0.0001)


beside(threading.Lock(), tried, served, count=3)

# KeyboardInterrupt while the main thread waits
for lock in threading.Lock(), threading.RLock():
    stop, inside, came = threading.Event(), [], 0
    threads = [threading.Thread(target=taker, args=(lock, stop, inside)) for _ in range(2)]
    for t in threads: t.start()

    def ring():
        r = random.Random()
        while not stop.is_set():
            time.sleep(r.random() * 0.006)
            if wanted: wanted.pop(); os.kill(os.getpid(), signal.SIGINT)

    wanted = []
    bell = threading.Thread(target=ring); bell.start()
    for _ in range(100):
        try:
            wanted.append(1)
            while True:
                with lock: pass  # an exception comes before the lock is had, or inside
        except KeyboardInterrupt: came += 1
    stop.set(); bell.join()
    for t in threads: t.join()
    print("interrupted", came, free(lock))


# exceptions sent to threads that wait
class Sent(BaseException): pass


lock, stop, inside, ends = threading.RLock(), threading.Event(), [], []


def target():
    try:
        while True:
            lock.acquire()
            try: time.sleep(0)
            finally: lock.release()
    except Sent: pass
    while lock._is_owned(): lock.release()
    ends.append(1)


t = threading.Thread(target=taker, args=(lock, stop, inside)); t.start()
for _ in range(20):
    ts = [threading.Thread(target=target) for _ in range(3)]
    for x in ts: x.start()
    time.sleep(0.004)
    for x in ts: ctypes.pythonapi.PyThreadState_SetAsyncExc(ctypes.c_ulong(x.ident), ctypes.py_object(Sent))
    for x in ts: x.join(60)
stop.set(); t.join()
print("sent", len(ends), free(lock))

# a condition whose lock was taken several times: the count comes back, and the owner
cond, turn, counts, stop, inside = threading.Condition(threading.RLock()), [0], [], threading.Event(), []
t = threading.Thread(target=taker, args=(cond, stop, inside)); t.start()


def waits(k):
    for n in range(k, 60, 3):
        with cond, cond, cond:
            while turn[0] != n: cond.wait()
            counts.append((cond._lock._is_owned(), cond._lock._recursion_count()))
            turn[0] += 1
            cond.notify_all()


ts = [threading.Thread(target=waits, args=(k,)) for k in range(3)]
for x in ts: x.start()
for x in ts: x.join(60)
stop.set(); t.join()
print("condition", turn, set(counts), free(cond))


# released by another thread than the one that took it
def pair(lock, inside):
    for _ in range(20):
        lock.acquire()
        use(lock, inside)
        x = threading.Thread(target=lock.release); x.start(); x.join()


beside(threading.Lock(), pair, count=3)

# the end of the program does not wait for ever for a lock that threads want
code = """
import threading, time, atexit
lock = threading.{}()
def f():
    while True:
        with lock: time.sleep(0.0005)
for _ in range(4): threading.Thread(target=f, daemon=True).start()
time.sleep(0.02)
for _ in range(5):
    with lock: time.sleep(0.002)
print("end")
"""
print([subprocess.run([sys.executable, "-c", code.format(n)], capture_output=True, timeout=60).stdout for n in ("Lock", "RLock") for _ in range(5)] == [b"end\n"] * 10)
