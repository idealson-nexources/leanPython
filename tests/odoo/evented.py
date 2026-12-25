#!/usr/bin/env python3
"""The server with processes (--workers=2) and its evented one (gevent): websockets that stay open, messages of the bus, many short connections.

  evented.py VENV DATABASE DATA_DIR PORT OUT [MESSAGES [CONNECTIONS]]     started by evented.sh, with the Python of a virtual environment that has psycopg2 and websocket-client

Each connection to the evented process is a greenlet of its own. The messages are written to the table of the bus as Odoo does, by this program: what is
measured is their delivery. Each socket must get every message, once, in order.
PROBE=PATH: the evented process says what it holds (probe.py) at the start, after the messages and after the connections; the types that grew are printed."""
import http.client, http.cookiejar, json, os, re, signal, subprocess, sys, threading, time, urllib.request
import psycopg2, websocket
venv, db, data, port, out = sys.argv[1:6]; N = int(sys.argv[6]) if len(sys.argv) > 6 else 15000; C = int(sys.argv[7]) if len(sys.argv) > 7 else 15000
SOCKETS, BATCH = 20, 50; ODOO, WORK = os.environ["ODOO"], os.environ["WORK"]; port = int(port); ev = port + 1
env = {k: v for k, v in os.environ.items() if not k.startswith(("PYTHON", "LEANPYTHON"))}
log = open(out + ".log", "w")
PROBE = os.environ.get("PROBE"); HERE = os.path.dirname(os.path.abspath(__file__))
srv = subprocess.Popen([venv + "/bin/python", HERE + "/probe.py" if PROBE else ODOO + "/odoo-bin", "server", "-c", WORK + "/odoo.conf", "--data-dir=" + data, "-d", db, f"--db-filter=^{db}$", "--workers=2", "--max-cron-threads=0",
    f"--http-port={port}", f"--gevent-port={ev}"], stdout=log, stderr=log, stdin=subprocess.DEVNULL, env=env)
con = lambda d: psycopg2.connect(host=os.environ["PGHOST"], user=os.environ["PGUSER"], password=os.environ["PGPASSWORD"], dbname=d)


def up(p, path):
    t = time.time()
    while time.time() - t < 300:
        try: return urllib.request.urlopen(f"http://127.0.0.1:{p}{path}", timeout=5).read()
        except OSError: time.sleep(0.5)
    sys.exit(f"nothing on port {p}: {out}.log")


def evented():
    """Process id and resident memory (MB) of the evented process."""
    for p in filter(str.isdigit, os.listdir("/proc")):
        try:
            a = open(f"/proc/{p}/cmdline").read().split("\0")
            if "gevent" in a and f"--gevent-port={ev}" in a: return int(p), int(re.search(r"VmRSS:\s+(\d+)", open(f"/proc/{p}/status").read())[1]) >> 10
        except OSError: pass
    return None, 0


held = None
def probe(when):
    """What the evented process holds now, against the time before."""
    global held
    p, m = evented(); print(f"{when}: resident {m} MB", flush=True)
    if not PROBE or not p: return
    f = f"{PROBE}.{p}"; os.path.exists(f) and os.unlink(f); os.kill(p, signal.SIGRTMIN + 3); t = time.time()
    while not os.path.exists(f) and time.time() - t < 120: time.sleep(0.2)
    if not os.path.exists(f): print("   no answer to the signal"); return
    r = json.load(open(f)); a, b = r["before"], r["after"]
    print(f"   collect: {r['collected']} objects in {r['seconds']:.2f} s; resident {a['resident'] >> 10} to {b['resident'] >> 10} MB; objects {a['objects']} to {b['objects']}; garbage {r['garbage']}")
    if held:
        d = {k: b["types"].get(k, 0) - held["types"].get(k, 0) for k in b["types"]}; print("   grew since the time before, after both collections:", b["objects"] - held["objects"], sorted(((v, k) for k, v in d.items() if v > 0), reverse=True)[:10])
    held = b


got = [[] for _ in range(SOCKETS)]; closed = [None] * SOCKETS
def listen(i, ws):
    try:
        while True:
            for n in json.loads(ws.recv()):
                if isinstance(n, dict) and n.get("message", {}).get("type") == "test.evented": got[i].append(n["message"]["payload"]["n"])
    except Exception as e: closed[i] = f"{type(e).__name__}: {e}"


bad = []
def connect(k):
    for _ in range(k):
        try:
            c = http.client.HTTPConnection("127.0.0.1", ev, timeout=30); c.request("GET", "/websocket/health", headers={"Connection": "close"}); r = c.getresponse(); b = r.read(); c.close()
            if r.status != 200 or json.loads(b) != {"status": "pass"}: bad.append(f"{r.status} {b[:80]!r}")
        except Exception as e: bad.append(f"{type(e).__name__}: {e}")


try:
    t = time.time(); up(port, "/web/health"); up(ev, "/websocket/health"); print(f"ready in {time.time() - t:.1f} s", flush=True); pid, mem = evented()
    jar = http.cookiejar.CookieJar(); op = urllib.request.build_opener(urllib.request.HTTPCookieProcessor(jar))
    r = op.open(urllib.request.Request(f"http://127.0.0.1:{port}/web/session/authenticate", json.dumps({"jsonrpc": "2.0", "params": {"db": db, "login": "admin", "password": "admin"}}).encode(), {"Content-Type": "application/json"})).read()
    print("login", json.loads(r)["result"]["username"]); cookie = "; ".join(f"{c.name}={c.value}" for c in jar)
    version = re.search(r"""_VERSION = ["']([^"']+)""", open(ODOO + "/addons/bus/websocket.py").read())[1]; cb, cs = con(db), con("postgres"); kb, ks = cb.cursor(), cs.cursor()
    kb.execute("select coalesce(max(id), 0) from bus_bus"); last = kb.fetchone()[0]; cb.commit(); socks = []
    for i in range(SOCKETS):
        ws = websocket.create_connection(f"ws://127.0.0.1:{ev}/websocket?version={version}", cookie=cookie, origin=f"http://127.0.0.1:{ev}", timeout=600); socks.append(ws)
        ws.send(json.dumps({"event_name": "subscribe", "data": {"channels": ["evented_test"], "last": last, "check_outdated": False}})); threading.Thread(target=listen, args=(i, ws), daemon=True).start()
    time.sleep(5); probe("sockets open"); t = time.time(); chan = json.dumps([db, "evented_test"], separators=(",", ":"))
    for a in range(0, N, BATCH):
        for n in range(a, min(a + BATCH, N)): kb.execute("insert into bus_bus (channel, message, create_date, write_date) values (%s, %s, now() at time zone 'utc', now() at time zone 'utc')", (chan, json.dumps({"type": "test.evented", "payload": {"n": n}})))
        cb.commit(); ks.execute("select pg_notify('imbus', %s)", (json.dumps([[db, "evented_test"]], separators=(",", ":")),)); cs.commit()
        while min(map(len, got)) < a and time.time() - t < 1200 and not any(closed): time.sleep(0.002)  # no more than a batch late
    while min(map(len, got)) < N and time.time() - t < 1200 and not any(closed): time.sleep(0.01)
    good = sum(g == list(range(N)) for g in got); print(f"messages: {N} to {SOCKETS} sockets in {time.time() - t:.1f} s; {good} sockets have all of them once and in order; received {min(map(len, got))} to {max(map(len, got))}; closed {[c for c in closed if c][:3]}", flush=True); probe("after the messages")
    t = time.time(); T = [threading.Thread(target=connect, args=(C // 4,)) for _ in range(4)]; [x.start() for x in T]; [x.join() for x in T]
    print(f"connections: {C // 4 * 4} in {time.time() - t:.1f} s; {len(bad)} failed {bad[:3]}"); probe("after the connections"); p2, m2 = evented(); print(f"evented process: the same {p2 == pid}, resident {mem} MB at the start, {m2} MB at the end; sockets still open {sum(c is None for c in closed)}")
finally:
    srv.terminate()
    try: srv.wait(60)
    except subprocess.TimeoutExpired: srv.kill(); print("the server did not stop in 60 s")
    print("errors in the log:", sum(bool(re.search(r" (ERROR|CRITICAL) |Traceback|RecursionError|LoopExit", l)) for l in open(out + ".log", errors="replace")))
