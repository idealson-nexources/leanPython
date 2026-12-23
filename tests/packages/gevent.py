from gevent import monkey

monkey.patch_all()

import socket
import threading
import time

import gevent
import gevent.core
from gevent.pool import Pool
from gevent.queue import Queue
from gevent.server import StreamServer

order = []
gevent.joinall([gevent.spawn(lambda n: (gevent.sleep(0.02 * n), order.append(n)), n) for n in (3, 1, 2)])
assert order == [1, 2, 3]

server = StreamServer(("127.0.0.1", 0), lambda s, a: s.sendall(s.recv(100).upper()))
server.start()


def ask(i):
    with socket.create_connection(server.address) as s:
        s.sendall(b"hello %d" % i)
        return s.recv(100)


assert Pool(10).map(ask, range(30)) == [b"HELLO %d" % i for i in range(30)]
server.stop()

q = Queue(1)
g = gevent.spawn(lambda: [q.put(i) for i in range(5)])
assert [q.get() for _ in range(5)] == list(range(5))

start = time.time()
threads = [threading.Thread(target=time.sleep, args=(0.2,)) for _ in range(20)]
for t in threads:
    t.start()
for t in threads:
    t.join()
assert time.time() - start < 2
with gevent.Timeout(0.05, False):
    gevent.sleep(5)
    raise AssertionError
bad = gevent.spawn(lambda: 1 / 0)
bad.join()
assert isinstance(bad.exception, ZeroDivisionError)
assert gevent.get_hub().threadpool.apply(lambda: 7) == 7
local = threading.local()
local.x = 1
seen = []
gevent.joinall([gevent.spawn(lambda n: (setattr(local, "x", n), gevent.sleep(0), seen.append(local.x)), n) for n in range(5)])
assert seen == list(range(5)) and local.x == 1
print("ok gevent")
