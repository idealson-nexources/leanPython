"""short.py NAME [ROUNDS]: threads that live a few milliseconds, 8 at a time, each with something of the package that dies with it (repeat.py runs this many times).

threads.py keeps its threads until the end; here the beginnings and the ends are what is tried: thread-local objects, last references dropped by a thread that ends,
collections in the middle of it. Printed: how many results were right, the exceptions."""
import collections, concurrent.futures as cf, gc, os, sys, threading, weakref

NAME, ROUNDS = sys.argv[1], int((sys.argv[2:] or [60])[0])


class Own(threading.local):
    """Each thread gets its own, made by __init__ in that thread."""
    def __init__(self, tag): self.tag, self.who, self.box = tag, threading.get_ident(), [threading.get_ident()]; self.box.append(self.box)


class Node:
    def __init__(self, x): self.x, self.me = x, self
    def __del__(self): dead.append(1)


dead, own = collections.deque(maxlen=10), Own("t")


def local(k):
    own.n = k; own.box.append(k); x = Node([k] * 20); y = weakref.ref(x)
    return own.tag == "t" and own.who == threading.get_ident() == own.box[0] and own.box[2:] == [k] and own.n == k and y() is x


def orjson():
    import orjson
    obj = {"a": [1, 2.5, None, "é"] * 30, "n": {str(i): {"v": i} for i in range(50)}}; data = orjson.dumps(obj)
    return lambda k: orjson.loads(orjson.dumps(obj)) == obj and orjson.dumps(orjson.loads(data)) == data


def lxml():
    from lxml import etree
    data = b"<r>" + b"".join(b"<a id='%d'>t<b/></a>" % i for i in range(60)) + b"</r>"; shared = etree.fromstring(data)
    def f(k): own.tree = t = etree.fromstring(data); return etree.tostring(t) == etree.tostring(shared) and len(t.xpath("//a[@id<30]")) == 30 and len(shared[k % 60]) == 1
    return f


def numpy():
    import numpy as np
    a = np.arange(3000.0); o = np.array([str(i) for i in range(200)], dtype=object); s = a[::-1].sum()
    def f(k): own.a = b = a + k; e = np.errstate(all="ignore"); e.__enter__(); return bool(b.sum() == s + 3000 * k) and (o + "x")[5] == "5x" and np.vectorize(lambda x: x + 1)(a[:9]).tolist() == list(range(1, 10))
    return f


def cryptography():
    from cryptography.hazmat.primitives.ciphers.aead import AESGCM
    from cryptography.hazmat.primitives import hashes
    c = AESGCM(bytes(32)); x = c.encrypt(bytes(12), b"a" * 5000, b"h")
    def f(k): own.h = h = hashes.Hash(hashes.SHA256()); h.update(b"x" * k); return len(h.finalize()) == 32 and c.decrypt(bytes(12), x, b"h") == b"a" * 5000
    return f


def greenlet():
    import greenlet
    def f(k):
        out = []; main = greenlet.getcurrent(); g = own.g = greenlet.greenlet(lambda x: [out.append(x), main.switch(x + 1), out.append(9)]); h = own.h = greenlet.greenlet(lambda: out.append(8)); h.switch()
        return g.switch(k) == k + 1 and out == [8, k]
    return f


def gevent():
    import gevent, gevent.pool
    def f(k): p = gevent.pool.Pool(3); r = p.map(lambda x: gevent.sleep(0) or x * k, range(6)); gevent.get_hub().destroy(destroy_loop=True); return r == [x * k for x in range(6)]
    return f


def uvloop():
    import asyncio, uvloop
    async def m(k):
        async def h(r, w): w.write(await r.readline()); w.close()
        s = await asyncio.start_server(h, "127.0.0.1", 0); r, w = await asyncio.open_connection(*s.sockets[0].getsockname()); w.write(b"%d\n" % k); x = await r.read(); w.close(); s.close()
        await asyncio.get_running_loop().run_in_executor(None, len, "a"); return x == b"%d\n" % k
    return lambda k: uvloop.run(m(k))


def asyncio():
    import asyncio
    async def m(k):
        async def h(r, w): w.write(await r.readline()); w.close()
        s = await asyncio.start_server(h, "127.0.0.1", 0); r, w = await asyncio.open_connection(*s.sockets[0].getsockname()); w.write(b"%d\n" % k); x = await r.read(); w.close(); s.close()
        return x == b"%d\n" % k and await asyncio.to_thread(len, "abc") == 3
    return lambda k: asyncio.run(m(k))


def sqlalchemy():
    import sqlalchemy as sa; from sqlalchemy.orm import DeclarativeBase, Mapped, Session, mapped_column, scoped_session, sessionmaker
    class B(DeclarativeBase): pass
    class U(B): __tablename__ = "u"; id: Mapped[int] = mapped_column(primary_key=True); n: Mapped[str]
    e = sa.create_engine("sqlite:///x.db", connect_args={"timeout": 60}); B.metadata.create_all(e); s = scoped_session(sessionmaker(e))
    with Session(e) as x: x.add_all([U(id=i, n=f"n{i}") for i in range(1, 30)]); x.commit()
    def f(k): r = s.scalars(sa.select(U).where(U.id < 20).order_by(U.id)).all(); ok = [u.n for u in r] == [f"n{i}" for i in range(1, 20)]; s.remove(); return ok
    return f


def requests():
    import http.server, requests
    class H(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"
        def do_POST(self): b = self.rfile.read(int(self.headers["Content-Length"])); self.send_response(200); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
        def log_message(self, *a): pass
    v = http.server.ThreadingHTTPServer(("127.0.0.1", 0), H); v.daemon_threads = True; threading.Thread(target=v.serve_forever, daemon=True).start(); u = f"http://127.0.0.1:{v.server_port}/"
    def f(k):
        own.s = s = requests.Session(); s.trust_env = False; ok = all(s.post(u, json={"k": [k, i]}).json() == {"k": [k, i]} for i in range(3)); return ok
    return f


def aiohttp():
    import asyncio, aiohttp; from aiohttp import web
    async def m(k):
        async def j(r): return web.json_response(await r.json())
        a = web.Application(); a.add_routes([web.post("/", j)]); r = web.AppRunner(a); await r.setup(); s = web.TCPSite(r, "127.0.0.1", 0); await s.start(); p = s._server.sockets[0].getsockname()[1]
        async with aiohttp.ClientSession() as c:
            async with c.post(f"http://127.0.0.1:{p}/", json=[k]) as q: x = await q.json()
        await r.cleanup(); return x == [k]
    return lambda k: asyncio.run(m(k))


def grpcio():
    import grpc
    v = grpc.server(cf.ThreadPoolExecutor(4)); v.add_generic_rpc_handlers((grpc.method_handlers_generic_handler("s", {"e": grpc.unary_unary_rpc_method_handler(lambda r, c: r[::-1]),
        "m": grpc.stream_stream_rpc_method_handler(lambda r, c: (x * 2 for x in r))}),)); p = v.add_insecure_port("127.0.0.1:0"); v.start(); shared = grpc.insecure_channel(f"127.0.0.1:{p}")
    def f(k):
        with grpc.insecure_channel(f"127.0.0.1:{p}", options=[("grpc.use_local_subchannel_pool", 1)]) as c: x = c.unary_unary("/s/e")(b"ab%d" % k, timeout=60)
        try: shared.unary_unary("/s/none")(b"", timeout=60)
        except grpc.RpcError as e: code = e.code()
        return x == (b"ab%d" % k)[::-1] and code is grpc.StatusCode.UNIMPLEMENTED and list(shared.stream_stream("/s/m")(iter([b"a", b"b"]), timeout=60)) == [b"aa", b"bb"]
    f.end = lambda: (shared.close(), v.stop(None).wait()); return f


def psycopg2():
    import psycopg2, psycopg2.pool
    d = f"host={os.environ['PSYCOPG2_TESTDB_HOST']} user=test dbname=psycopg2_test"; shared = psycopg2.connect(d); shared.autocommit = True
    def f(k):
        own.c = c = psycopg2.connect(d)
        with c, c.cursor() as q: q.execute("select %s, %s::text, array[1, %s]", (k, "é", k)); ok = q.fetchall() == [(k, "é", [1, k])]
        with shared.cursor() as q: q.execute("select g from generate_series(1, 50) g"); return ok and len(q.fetchall()) == 50
    return f


def processes():
    import multiprocessing as mp
    c = {n: mp.get_context(n) for n in ("fork", "spawn")}
    def f(k):
        x = c["spawn" if k % 40 == 0 else "fork"]; q = x.SimpleQueue(); p = x.Process(target=child, args=(q, k)); p.start(); r = q.get(); p.join(); return r == k * 2 and p.exitcode in (0, None)  # None: another thread waited for it first, with CPython too
    return f


def child(q, k):
    t = threading.Thread(target=lambda: q.put(k * 2)); t.start(); t.join()


def manager():
    import multiprocessing.managers as mm
    m = mm.SyncManager(); m.start()
    def f(k):
        c = m.Condition(); d = m.dict(); go = threading.Event()
        def w():
            with c: go.set(); c.wait(30); d["x"] = k
        t = threading.Thread(target=w); t.start(); go.wait()
        with c: c.notify_all()
        t.join(); return d["x"] == k
    f.end = m.shutdown; return f


def main():
    f = globals()[NAME](); right, errors, lock = [0], collections.Counter(), threading.Lock()
    def work(k):
        try: a, b = local(k), f(k); why = "" if a and b is True else f"{'local ' * (not a)}{'result' * (b is not True)}"
        except BaseException as e: why = f"{type(e).__name__}: {e}"[:200]
        with lock:
            if why: errors[why] += 1
            else: right[0] += 1
    stop = threading.Event()
    def collect():
        while not stop.wait(0.01): gc.collect(0)
        gc.collect()
    c = threading.Thread(target=collect); c.start()
    for r in range(ROUNDS):
        ts = [threading.Thread(target=work, args=(r * 8 + k,)) for k in range(8)]
        for t in ts: t.start()
        for t in ts: t.join()
    stop.set(); c.join(); getattr(f, "end", lambda: None)()
    print(NAME, right[0], "of", ROUNDS * 8, dict(errors.most_common(5)))


if __name__ == "__main__": main()
