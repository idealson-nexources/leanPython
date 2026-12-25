#!/usr/bin/env python3
"""servers.py OUT INTERPRETER CPYTHON [NAME ...]: servers that last. Each answers 100,000 requests, those of gevent 300,000 (their -cycles 100,000; REQUESTS: another number, for all), once run by each interpreter; the client is always run by CPython.

8 clients at once, a new connection after 5 requests; 1 request in 100 makes the handler raise, 1 in 1000 is left without waiting for the answer,
1 in 50 has 100 KB that a task holds when it is stopped (`late`: gevent's Timeout and kill, asyncio.timeout; the others just answer), 1 in 50 stops in the middle of its 100 KB (`cut`). In 10 rounds: after each, gc.collect() in the server,
then its memory (VmRSS), threads and open files. At the end SIGTERM, and the status of the process. Compared: each answer (status, headers without Date and Server, body), the tracebacks of our exception,
the status. OUT/NAME.{ours,cpython}: a line for each request; .err: what the server wrote. Environments in OUT, made at the first run.
Written by servers.py itself:  servers.py serve NAME   (a server; prints its port and process)"""
import gc, json, os, re, signal, socket, subprocess, sys, threading, time, zlib

PIP = "gevent aiohttp uvicorn httptools uvloop psycopg2-binary".split()
MANY = 300000  # for gevent: with a fault that left a level of calls at each greenlet, StreamServer stopped after 120,000 requests only, pywsgi after 70,000
NAMES = "http.server socketserver gevent-stream gevent-pywsgi aiohttp uvicorn uvicorn-uvloop psycopg2-pool".split()
NAMES += ["gevent-stream-cycles", "gevent-pywsgi-cycles"]  # each request leaves an object of 10 KB that holds itself, and nobody calls gc.collect(): does the collector run by itself?
CYCLES = False
LINES = "socketserver", "gevent-stream", "psycopg2-pool"  # our own protocol: `KIND N LENGTH\n` body; the others speak HTTP


def answer(kind, n, body):
    if kind == "gc":
        if not CYCLES: gc.collect()
        return b"%d" % len(gc.get_objects())
    if CYCLES: a = [bytearray(10000)]; a.append(a)
    if kind == "error": raise ValueError(f"asked {n}")
    if kind == "big": return (b"%d," % n) * 8000
    if kind == "json": d = json.loads(body); d["sum"] = sum(d["list"]); d["text"] = d["text"].upper(); return json.dumps(d, sort_keys=True).encode()
    return f"{kind} {n} {len(body)} {n / 7:.6f} é".encode()


async def later(kind, n, body):
    import asyncio
    async def hold(): data = bytes(bytearray(body)); await asyncio.sleep(9); return data
    if kind == "late":
        try:
            async with asyncio.timeout(.005): await hold()
        except TimeoutError: pass
    return answer(kind, n, body)


def path(p): _, kind, n = p.split("/"); return kind, int(n)


def talk(f, reply=answer):  # one connection of our protocol
    while line := f.readline():
        kind, n, size = line.split(); b = reply(kind.decode(), int(n), f.read(int(size))); f.write(b"200 %d\n" % len(b) + b); f.flush()


def serve(name):
    global CYCLES
    CYCLES = name.endswith("-cycles"); name = name.removesuffix("-cycles")
    ready = lambda port: print(port, os.getpid(), flush=True)
    def threads(server):
        signal.signal(signal.SIGTERM, lambda *a: threading.Thread(target=server.shutdown).start()); ready(server.server_address[1]); server.serve_forever(); server.server_close()
    if name == "http.server":
        import http.server
        class H(http.server.BaseHTTPRequestHandler):
            protocol_version = "HTTP/1.1"
            def do_POST(self):
                b = answer(*path(self.path), self.rfile.read(int(self.headers["Content-Length"]))); self.send_response(200); self.send_header("Content-Length", str(len(b))); self.end_headers(); self.wfile.write(b)
            def log_message(self, *a): pass
        class S(http.server.ThreadingHTTPServer): request_queue_size = 128
        threads(S(("127.0.0.1", 0), H))
    elif name in ("socketserver", "psycopg2-pool"):
        import socketserver
        reply = answer
        if name == "psycopg2-pool":
            import psycopg2.pool
            pool = psycopg2.pool.ThreadedConnectionPool(8, 40, host=os.environ["PSYCOPG2_TESTDB_HOST"], user="test", dbname="psycopg2_test")
            c = pool.getconn(); c.cursor().execute("create table if not exists served (n int, kind text, body bytea)"); c.commit(); pool.putconn(c)
            def reply(kind, n, body):
                if kind == "gc": return answer(kind, n, body)
                c = pool.getconn()
                try:
                    with c, c.cursor() as k:
                        k.execute("insert into served values (%s, %s, %s)", (n, kind, body))
                        if kind == "error": k.execute("select 1/0")
                        k.execute("select %s::int, %s::text, %s::bytea, array[1, %s], now() > '2020-01-01', 1.50::numeric, null, date '2024-02-29' from generate_series(1, %s)", (n, kind + " é", body, n, 200 if kind == "big" else 2))
                        return repr([tuple(bytes(x) if isinstance(x, memoryview) else x for x in r) for r in k.fetchall()]).encode()
                finally: pool.putconn(c)
        class H(socketserver.StreamRequestHandler):
            wbufsize = -1
            def handle(self): talk(self, reply)
            def readline(self): return self.rfile.readline()
            def read(self, n): return self.rfile.read(n)
            def write(self, b): self.wfile.write(b)
            def flush(self): self.wfile.flush()
        class S(socketserver.ThreadingTCPServer): request_queue_size = 128; daemon_threads = True
        threads(S(("127.0.0.1", 0), H))
    elif name.startswith("gevent"):
        import gevent, gevent.server, gevent.pywsgi
        def reply(kind, n, body):
            def hold(): data = bytes(bytearray(body)); gevent.sleep(9); return data
            if kind == "late" and n // 50 % 2: g = gevent.spawn(hold); gevent.sleep(0); g.kill()
            elif kind == "late":
                with gevent.Timeout(.005, False): hold()
            return answer(kind, n, body)
        def stream(s, address):
            with s.makefile("rwb") as f: talk(f, reply)
        def app(env, start):
            b = reply(*path(env["PATH_INFO"]), env["wsgi.input"].read()); start("200 OK", [("Content-Length", str(len(b)))]); return [b]
        s = gevent.server.StreamServer(("127.0.0.1", 0), stream) if name == "gevent-stream" else gevent.pywsgi.WSGIServer(("127.0.0.1", 0), app, log=None)
        gevent.signal_handler(signal.SIGTERM, s.stop); s.start(); ready(s.server_port); s._stop_event.wait()
    elif name == "aiohttp":
        from aiohttp import web
        import logging; logging.basicConfig()
        async def h(r): return web.Response(body=await later(r.match_info["kind"], int(r.match_info["n"]), await r.read()))
        a = web.Application(); a.router.add_post("/{kind}/{n}", h); s = socket.create_server(("127.0.0.1", 0), backlog=128); ready(s.getsockname()[1]); web.run_app(a, sock=s, print=None, access_log=None)
    else:
        import uvicorn
        async def app(scope, receive, send):
            b, more = b"", True
            while more: m = await receive(); b += m.get("body", b""); more = m.get("more_body", False)
            b = await later(*path(scope["path"]), b)
            await send({"type": "http.response.start", "status": 200, "headers": [(b"content-length", b"%d" % len(b))]}); await send({"type": "http.response.body", "body": b})
        fast = name == "uvicorn-uvloop"; s = socket.create_server(("127.0.0.1", 0), backlog=128); ready(s.getsockname()[1])
        uvicorn.Server(uvicorn.Config(app, loop="uvloop" if fast else "asyncio", http="httptools" if fast else "h11", lifespan="off", log_level="error")).run(sockets=[s])


class Client:
    def __init__(self, port, lines, k): self.port, self.lines, self.k, self.s, self.made = port, lines, k, None, 0
    def close(self):
        if self.s: self.f.close(); self.s.close(); self.s = None
    def ask(self, kind, n, body, leave=False, cut=False):
        if not self.s:  # one source address after another: the ports of one would run out
            self.made += 1; self.s = socket.create_connection(("127.0.0.1", self.port), 60, (f"127.0.{self.k + 1}.{self.made % 200 + 1}", 0)); self.f = self.s.makefile("rb")
        self.s.sendall((b"%s %d %d\n" % (kind.encode(), n, len(body)) if self.lines else b"POST /%s/%d HTTP/1.1\r\nHost: a\r\nContent-Length: %d\r\n\r\n" % (kind.encode(), n, len(body))) + (body[:len(body) // 2] if cut else body))
        if leave or cut: self.close(); return "left", b""
        self.s.setsockopt(socket.IPPROTO_TCP, socket.TCP_QUICKACK, 1)  # else a server that sends head and body apart waits 40 ms for us
        first = self.f.readline()
        if not first: self.close(); return "closed", b""
        if self.lines: status, size = first.split(); return status.decode(), self.f.read(int(size))
        head = []
        while (l := self.f.readline().strip().lower()): head.append(l)
        size = next((int(l.split(b":")[1]) for l in head if l.startswith(b"content-length")), None); b = self.f.read(size)
        if size is None or b"connection: close" in head: self.close()
        return first.decode().strip() + " " + repr(sorted(l for l in head if not l.startswith((b"date:", b"server:")))), b


def load(name, port, pid, total, out):
    """The client: the state of the server after each round, and whether it went to the end."""
    lines, got, bad = name.removesuffix('-cycles') in LINES, [None] * total, []; clients = [Client(port, lines, k) for k in range(8)]
    def some(k, a, b):
        c = clients[k]
        for n in range(a + k, b, 8):
            if len(bad) > 40: return
            kind = "error" if n % 100 == 50 else "late" if n % 50 == 27 else "cut" if n % 50 == 29 else "big" if n % 20 == 3 else "json" if n % 2 else "text"
            body = json.dumps({"n": n, "text": "abc é" * (n % 50), "list": list(range(n % 30))}).encode()
            if kind in ("late", "cut"): body = b"x" * 100000
            if n // 8 % 5 == 0: c.close()
            try: status, b_ = c.ask(kind, n, body, n % 1000 == 7, kind == "cut")
            except (OSError, ValueError) as e: status, b_ = f"{type(e).__name__}: {e}", b""; bad.append(n); c.close()
            got[n] = f"{n} {kind} {status} {len(b_)} {zlib.crc32(b_):x}"
    states, step = [], total // 10
    for r in range(10):
        ts = [threading.Thread(target=some, args=(k, r * step, (r + 1) * step)) for k in range(8)]; [t.start() for t in ts]; [t.join() for t in ts]; [c.close() for c in clients]
        if len(bad) > 40: break
        time.sleep(.3)
        try: c = Client(port, lines, 9); c.ask("gc", 0, b""); objects = int(c.ask("gc", 0, b"")[1]); c.close()
        except (OSError, ValueError) as e: bad.append(-1); break
        s = open(f"/proc/{pid}/status").read(); states.append([int(re.search(w + r":\s+(\d+)", s)[1]) for w in ("VmRSS", "Threads", "VmHWM")] + [len(os.listdir(f"/proc/{pid}/fd")), objects])
    open(out, "w").write("\n".join(x or "not asked" for x in got) + "\n"); return states, sorted(bad)


def run(out, which, name, total):
    c = [f"{out}/env-{which}/bin/python", "-P", os.path.abspath(__file__), "serve", name]; o = f"{out}/{name}.{which}"; t = time.monotonic()
    if name.startswith("psycopg2"): c = [os.path.dirname(c[2]) + "/suites/psycopg2.sh"] + c
    with open(o + ".err", "wb") as err: p = subprocess.Popen(c, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=err, start_new_session=True)
    try:
        first = p.stdout.readline().split()
        if len(first) != 2: return {"status": f"did not start: {open(o + '.err').read().strip()[-200:]}"}
        port, pid = map(int, first); states, bad = load(name, port, pid, total, o); seconds = time.monotonic() - t
        try: os.kill(pid, signal.SIGTERM); status = p.wait(30)
        except ProcessLookupError: status = p.wait(30)
        except subprocess.TimeoutExpired: status = "still there 30 s after SIGTERM"
    finally:
        try: os.killpg(p.pid, signal.SIGKILL if not name.startswith("psycopg2") else signal.SIGTERM)
        except ProcessLookupError: pass
    e = open(o + ".err", errors="replace").read(); asked = len(re.findall(r"ValueError: asked \d|DivisionByZero: division", e))  # not from the start of a line: threads write into each other's
    return {"status": status, "seconds": round(seconds), "states": states, "failed": bad, "asked": asked, "others": e.count("Traceback (most recent") - asked}


def main():
    out, ours, cpython, *names = sys.argv[1:]; out = os.path.abspath(out); os.makedirs(out, exist_ok=True); worst = 0
    for w, e in ("ours", ours), ("cpython", cpython):
        if not os.path.exists(f"{out}/env-{w}/ok"):
            subprocess.run([os.path.abspath(e), "-m", "venv", f"{out}/env-{w}"], check=True); subprocess.run([f"{out}/env-{w}/bin/python", "-m", "pip", "install", "-q", *PIP], check=True); open(f"{out}/env-{w}/ok", "w")
    for name in names or NAMES:
        total = int(os.environ.get("REQUESTS") or (MANY if name in ("gevent-stream", "gevent-pywsgi") else 100000)); r = {w: run(out, w, name, total) for w in ("cpython", "ours")}; a, b = r["cpython"], r["ours"]; why = []
        if "states" in a and "states" in b:
            x, y = (open(f"{out}/{name}.{w}").read().split("\n") for w in ("cpython", "ours")); d = [(i, j) for i, j in zip(x, y) if i != j]
            if d: why.append(f"{len(d)} answers differ, first:\n    CPython {d[0][0][:200]}\n    ours    {d[0][1][:200]}")
            if b["failed"]: why.append(f"{len(b['failed'])} requests failed" + (f", stopped at about {min(n for n in b['failed'])}" if len(b["failed"]) > 40 or -1 in b["failed"] else ""))
        if a["status"] != b["status"]: why.append(f"status {b['status']}, CPython {a['status']}")
        if a.get("asked") != b.get("asked"): why.append(f"{b.get('asked')} tracebacks of our exception, CPython {a.get('asked')}")
        print("DIFFERENT" if why else "ok       ", name, "; ".join(why)); worst |= bool(why)
        for w in r:
            if s := r[w].get("states"):
                m = [i[0] for i in s]; h = m[len(m) // 2:]; per = (h[-1] - h[0]) * 1024 / max(1, (len(h) - 1) * total // 10)
                print(f"    {w}: {r[w]['seconds']} s; KB {m}; {per:.1f} bytes a request in the second half{' GROWS' if len(h) > 1 and all(q > p for p, q in zip(h, h[1:])) and h[-1] - h[0] > 200 else ''}; at most {s[-1][2]} KB; threads {s[0][1]} to {s[-1][1]}, files {s[0][3]} to {s[-1][3]}, objects {s[0][4]} to {s[-1][4]}; other tracebacks {r[w]['others']}")
        sys.stdout.flush()
    return worst


if __name__ == "__main__": sys.exit(serve(sys.argv[2]) if sys.argv[1] == "serve" else main())
