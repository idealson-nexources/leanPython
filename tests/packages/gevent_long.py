# What a greenlet takes is given back when it ends, whatever its end: 10,000 calls of C may be in progress, and a server makes more greenlets than that.
#   gevent_long.py [turns [requests]]      default: 1,500 of each; one call kept by each turn is an error, and so is memory that grows
import gc
import os
import subprocess
import sys
import threading
import time

import gevent
import gevent.socket
from gevent.event import AsyncResult, Event
from gevent.lock import BoundedSemaphore
from gevent.pool import Pool
from gevent.queue import Queue
from gevent.server import StreamServer
from greenlet import GreenletExit, getcurrent, greenlet

N = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
REQUESTS = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
main = getcurrent()
hub = gevent.get_hub()
hub.exception_stream = None


def nested(n):
    x = 1
    for _ in range(n):
        x = [x]
    return x


def works(n):
    try:
        return nested(n) == nested(n)
    except RecursionError:
        return False


known = {}


def levels(place):
    "how deep a comparison may go from here: what C code has left"
    low, high = known.get(place, 0), 10001
    if not works(low):
        low, high = 0, low
    elif not works(low + 1):
        return low
    while high - low > 1:
        n = (low + high) // 2
        low, high = (n, high) if works(n) else (low, n)
    known[place] = low
    return low


def functions(n=0):
    try:
        return functions(n + 1)
    except RecursionError:
        return n


def room(place):
    return levels(place), functions()


def rooms():
    "in this greenlet, in a new one, in one of gevent and in the hub, called by its loop"
    got = AsyncResult()
    hub.loop.run_callback(lambda: got.set(room("hub")))
    return room("main"), greenlet(room).switch("greenlet"), gevent.spawn(room, "gevent").get(), got.get()


def memory():
    gc.collect()
    if sys.platform == "darwin":
        return int(subprocess.check_output(["ps", "-o", "rss=", "-p", str(os.getpid())])) / 1024
    with open("/proc/self/statm") as f:
        return int(f.read().split()[1]) / 256


def check(name, turn, n=N):
    start = time.monotonic()
    for _ in range(50):
        turn()
    gc.collect()
    rooms()
    before = rooms()
    for _ in range(n // 2):
        turn()
    half = memory()
    for _ in range(n // 2):
        turn()
    grown = memory() - half
    after = rooms()
    print(name, "same" if before == after else f"before {before} after {after}", *[] if grown < 12 else [f"{grown:.0f} MB more"], flush=True)
    print(f"{name}: {time.monotonic() - start:.1f} s, {grown:.1f} MB", file=sys.stderr)


def attempt(f, *a):
    try:
        return f(*a)
    except Exception as e:
        return type(e).__name__


# greenlets alone
def wait(*_):
    main.switch()


def stubborn():
    try:
        main.switch()
    except (KeyError, GreenletExit):
        main.switch()


def started(run=wait):
    g = greenlet(run)
    g.switch()
    return g


def cycle():
    g = started()
    g.me = [g]


def killed():
    started().throw()


def thrown():
    g = started()
    assert attempt(g.throw, KeyError) == "KeyError" and g.dead


def caught():
    g = started(stubborn)
    g.throw(KeyError)
    g.switch()
    assert g.dead


def nested_greenlets():
    greenlet(lambda: greenlet(lambda: greenlet(int).switch()).switch()).switch()


def in_calls():
    "left in the middle of calls that C code makes"
    g = greenlet(lambda: sorted([2, 1], key=lambda x: main.switch() or x))
    while not g.dead:
        g.switch()


check("end", lambda: greenlet(int).switch())
check("exception", lambda: attempt(greenlet(lambda: 1 / 0).switch))
check("GreenletExit", lambda: greenlet(lambda: exec("raise GreenletExit", {"GreenletExit": GreenletExit})).switch())
check("killed", killed)
check("throw", thrown)
check("throw caught", caught)
check("never started", lambda: greenlet(int))
check("never ended", started)
# few of them: CPython never frees these
check("never ended, in a cycle", cycle, N // 10)
check("inside others", nested_greenlets)
check("left within calls", in_calls)


def in_thread():
    def work():
        here = getcurrent()
        greenlet(int).switch()
        kept.append([greenlet(lambda: here.switch()) for _ in range(5)])
        for g in kept[-1]:
            g.switch()

    kept = []
    t = threading.Thread(target=work)
    t.start()
    t.join()


check("in threads", in_thread, N // 10)

# gevent
check("spawn, get", lambda: gevent.spawn(int).get())
check("spawn, exception", lambda: attempt(gevent.spawn(lambda: 1 / 0).get), N // 4)
check("spawn, sleep", lambda: gevent.spawn(gevent.sleep, 0).join())
check("spawn, joinall", lambda: gevent.joinall([gevent.spawn(int) for _ in range(5)]), N // 5)


def kill():
    g = gevent.spawn(gevent.sleep, 100)
    gevent.sleep(0)
    g.kill()
    gevent.spawn(int).kill()


def chain(n, end):
    "each greenlet makes the next one, without the first one"
    if n:
        gevent.spawn(chain, n - 1, end)
        gevent.sleep(0)
    else:
        end.set()


def events():
    e, r = Event(), AsyncResult()
    gevent.spawn(lambda: (e.wait(), r.set(1)))
    gevent.spawn(e.set)
    assert r.get() == 1


def queue():
    q = Queue(1)
    gevent.spawn(lambda: [q.put(i) for i in range(3)])
    assert [q.get() for _ in range(3)] == [0, 1, 2]


def timeout():
    with gevent.Timeout(0.0001, False):
        gevent.sleep(1)
        raise AssertionError
    attempt(gevent.with_timeout, 1, gevent.sleep, 0)


def chains():
    end = Event()
    gevent.spawn(chain, 100, end)
    end.wait()


sem = BoundedSemaphore(2)


def semaphore():
    def use():
        with sem:
            gevent.sleep(0)

    gevent.joinall([gevent.spawn(use) for _ in range(4)])


check("kill", kill)
check("chain", chains, N // 100)
check("event", events)
check("queue", queue)
check("timeout", timeout, N // 4)
check("semaphore", semaphore, N // 4)
check("pool", lambda: Pool(3).map(abs, range(5)), N // 5)
check("thread pool", lambda: hub.threadpool.apply(int), N // 5)
check("callback", lambda: (hub.loop.run_callback(int), gevent.sleep(0)))


def held(body, f, *a):
    f(*a)


def kill_held():
    g = gevent.spawn(held, bytearray(60000), gevent.sleep, 100)
    gevent.sleep(0)
    g.kill()


def timeout_held():
    try:
        with gevent.Timeout(0.0001):
            held(bytearray(60000), gevent.sleep, 1)
    except gevent.Timeout:
        pass


# what a greenlet had goes with it, though the loop of the hub never returns
check("kill, 60 kB each", kill_held)
check("timeout, 60 kB each", timeout_held)


def frames(f):
    out = []
    while f:
        out.append((f.f_code.co_name, f.f_lineno, sorted(f.f_locals), f.f_locals.get("body")))
        f = f.f_back
    return out


def dying(body, stop):
    x = len(body)
    try:
        stop()
    except (GreenletExit, KeyError):
        again = x + 1
        stop()
        return body, again


def asleep():
    "greenlets stopped in the middle of their end stay as they are while many others end"
    go = Event()
    a = gevent.spawn(dying, b"a", go.wait)
    gevent.sleep(0)
    a.kill(block=False)
    gevent.sleep(0)
    b = greenlet(dying)
    b.switch(b"b", main.switch)
    b.throw(KeyError)
    was = frames(a.gr_frame), frames(b.gr_frame)
    for _ in range(200):
        kill()
        killed()
        thrown()
        timeout()
    assert (frames(a.gr_frame), frames(b.gr_frame)) == was
    seen = a.gr_frame, b.gr_frame
    for _ in range(200):
        kill()
        killed()
    assert (frames(a.gr_frame), frames(b.gr_frame)) == was and seen == (a.gr_frame, b.gr_frame)
    go.set()
    return [[x[0] for x in w] for w in was], a.get(), b.switch(), a.gr_frame, b.gr_frame, frames(seen[0])[0][2:], frames(seen[1])[0][2:]


print(asleep())


class Node:
    alive = most = 0

    def __init__(self, body=None):
        self.me = self
        Node.alive += 1
        Node.most = max(Node.most, Node.alive)

    def __del__(self):
        Node.alive -= 1


def nodes():
    for _ in range(10):
        Node()


def cycles(name, turn, n):
    "greenlet turns the collector off and on at each change of stack: it must come all the same"
    gc.collect()
    Node.alive = Node.most = 0
    old = gc.get_threshold()
    gc.set_threshold(5000)
    for _ in range(n):
        turn()
    gc.set_threshold(*old)
    print(name, "bounded" if Node.most < 6 * n else f"{Node.most} alive of {10 * n}")


cycles("cycles in greenlets", lambda: greenlet(nodes).switch(), 60000)
cycles("cycles in greenlets of gevent", lambda: gevent.spawn(nodes).get(), 60000)


def hub_in_thread():
    def work():
        gevent.spawn(int).get()
        gevent.get_hub().destroy()

    t = threading.Thread(target=work)
    t.start()
    t.join()


check("hub in threads", hub_in_thread, N // 40)

server = StreamServer(("127.0.0.1", 0), lambda s, a: s.sendall(s.recv(100).upper()))
server.start()


def request():
    with gevent.socket.create_connection(server.address) as s:
        s.sendall(b"hello")
        assert s.recv(100) == b"HELLO"


check("requests, one by one", request, REQUESTS // 2)
check("requests, ten at a time", lambda: gevent.joinall([gevent.spawn(request) for _ in range(10)], raise_error=True), REQUESTS // 20)
server.stop()
print("ok")
