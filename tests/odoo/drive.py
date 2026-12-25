"""Odoo's server inside one process, without a socket: the same requests for each interpreter, in phases, with the processor time and the memory of each.
Started by drive.sh, which says how; from Python: drive.py OUT DATABASE DATA_DIR.

Phases: 6 blocks (the panel of blocks of the website editor, `ir.ui.view/render_public_asset`, then the same again as 7), 1 views (get_views of a quarter of the windows), 2 assets (the JavaScript bundle, which goes through regular expressions), 3 pages (12 pages of the site,
for the first time), 4 again (the same, three times), 5 first (login and the web client, before the others).
Environment: PHASES, those that are wanted; EVERY, one window out of N (4); STACKS=ms, samples of the Python stacks for stacks.py; CENSUS=1, what fills the memory
at the end, in WORK/drive-NAME.census, for tests/speed/census/census.py."""
import json, mmap, os, re, signal, sys, time

OUT, DB, DATA = sys.argv[1:4]
EVERY = int(os.environ.get("EVERY", "4")); WANT = os.environ.get("PHASES", "views,assets,pages,again").split(","); STACKS = float(os.environ.get("STACKS", "0"))
ODOO, WORK = os.environ["ODOO"], os.environ["WORK"]
sys.path.insert(0, ODOO); sys.argv[:] = [ODOO + "/odoo-bin"]
# tests/speed/samples.py reads the current phase here
sampler = None
if os.environ.get("SAMPLE_PHASE"):
    with open(os.environ["SAMPLE_PHASE"], "r+b") as f: sampler = mmap.mmap(f.fileno(), 4096)
phase, stacks = 0, {}


def tick(sig, f):
    if not phase: return
    k = [phase, f.f_lineno]
    while f is not None: k.append(f.f_code); f = f.f_back
    k = tuple(k); stacks[k] = stacks.get(k, 0) + 1


def memory():
    d = dict(re.findall(r"(\w+):\s+(\d+) kB", open("/proc/self/status").read()))
    return f"resident {int(d['VmRSS']) >> 10} MB, addresses {int(d['VmSize']) >> 10} MB"


times = {}
def run(p, f):
    global phase
    t, w = time.process_time(), time.time(); phase = p
    if sampler: sampler[0] = p
    f(); phase = 0
    if sampler: sampler[0] = 0
    times[p] = time.process_time() - t
    print(f"phase {p} {f.__name__:7} processor {times[p]:6.2f} s, clock {time.time() - w:6.2f} s, {memory()}", flush=True)


import odoo.cli
from odoo.tools import config
config.parse_config(["-c", WORK + "/odoo.conf", "--data-dir=" + DATA, "-d", DB, f"--db-filter=^{DB}$", "--max-cron-threads=0", "--no-http",
    "--limit-memory-hard=0", "--limit-memory-soft=0", "--limit-time-cpu=0", "--limit-time-real=0"], setup_logging=True)
from odoo.service import server
server.start(preload=[], stop=True)
from odoo.http.router import root
from odoo.orm.registry import Registry
import odoo.http
from werkzeug.test import Client
root.initialize(); Registry(DB); client = Client(root); rows, n, bundle = [], 0, None
print(f"ready         processor {time.process_time():6.2f} s, {memory()}", flush=True)
BROWSER = {"HTTP_HOST": "127.0.0.1:8300", "REMOTE_ADDR": "127.0.0.1", "HTTP_USER_AGENT": "Python-urllib/3.12"}


def get(path, data=None):
    t, w = time.process_time(), time.time()
    r = client.open(path, method="GET" if data is None else "POST", data=data, content_type=None if data is None else "application/json",
        base_url="http://127.0.0.1:8300", environ_overrides=BROWSER, follow_redirects=True)
    b = r.get_data(); rows.append((phase, path, time.process_time() - t, time.time() - w, r.status_code, len(b))); return r, b


def rpc(path, **params):
    global n
    n += 1; r = json.loads(get(path, json.dumps({"jsonrpc": "2.0", "id": n, "method": "call", "params": params}).encode())[1])
    return r.get("result", {"error": str(r)[:300]})


def kw(model, method, *a, **k): return rpc(f"/web/dataset/call_kw/{model}/{method}", model=model, method=method, args=list(a), kwargs=k)


def first():
    global bundle
    get("/web/login"); r = rpc("/web/session/authenticate", db=DB, login="admin", password="admin"); print("logged in as", r.get("username", r))
    bundle = re.search(rb'/web/assets/[^"]*web\.assets_web[^"]*\.js', get("/odoo")[1])[0].decode()


def blocks():
    r = kw("ir.ui.view", "render_public_asset", "website.snippets", {}, context={"lang": "en_US", "website_id": 1})
    print("blocks", len(r) if isinstance(r, str) else str(r)[:200])


def views():
    seen = set()
    for a in kw("ir.actions.act_window", "search_read", [], ["name", "res_model", "view_mode", "domain", "context"], order="id"):
        modes = tuple(v for v in a["view_mode"].split(",") if v != "qweb"); key = (a["res_model"], modes)
        if key in seen: continue
        seen.add(key)
        if len(seen) % EVERY == 0:
            kw(a["res_model"], "get_views", views=[[False, v] for v in modes] + [[False, "search"]], options={"action_id": a["id"], "toolbar": True, "load_filters": True})


def assets(): r, b = get(bundle); print("bundle", r.status_code, len(b), "bytes")


def pages():
    for p in ["/", "/shop", "/event", "/slides", "/jobs", "/contactus", "/web/login", "/nothing-here", "/shop/acoustic-bloc-screens-23",
            "/event/conference-for-architects-3/register", "/slides/basics-of-gardening-1", "/shop/category/desks-1"]: get(p)


def again():
    for _ in range(3): pages()


if STACKS: signal.signal(signal.SIGPROF, tick); signal.setitimer(signal.ITIMER_PROF, STACKS / 1000, STACKS / 1000)
run(5, first)
if "blocks" in WANT: run(6, blocks); run(7, blocks)
if "views" in WANT: run(1, views)
if "assets" in WANT: run(2, assets)
client = Client(root)
if "pages" in WANT or "again" in WANT: run(3, pages)
if "again" in WANT: run(4, again)
if STACKS:
    signal.setitimer(signal.ITIMER_PROF, 0); codes = {}
    L = [(k[0], k[1], [codes.setdefault((c.co_filename, c.co_qualname, c.co_firstlineno), len(codes)) for c in k[2:]], v) for k, v in stacks.items()]
    json.dump({"times": times, "codes": list(codes), "stacks": L}, open(OUT + ".stacks.json", "w"))
json.dump(rows, open(OUT + ".rows.json", "w"))
if os.environ.get("CENSUS"):
    sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "speed", "census")); import census
    census.dump(OUT + ".census")
sys.stdout.flush(); os._exit(0)
