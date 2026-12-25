"""Runs odoo-bin; at SIGRTMIN+3 (Odoo has SIGUSR1 and 2) the process writes to $PROBE.PID what it holds: resident memory, objects known to the collector by type, before and after gc.collect().
With PROBE_END it does so when it ends. Stands in the place of odoo-bin (evented.py and tests.py with PROBE set), because the server starts its evented process with the same program; Odoo's sources are left alone."""
import atexit, collections, gc, json, os, re, resource, signal, sys, time, traceback


def count():
    c = collections.Counter(f"{type(o).__module__}.{type(o).__qualname__}" for o in gc.get_objects())
    m = dict(re.findall(r"(\w+):\s+(\d+) kB", open("/proc/self/status").read())); roll = dict(re.findall(r"(\w+):\s+(\d+) kB", open("/proc/self/smaps_rollup").read()))
    return {"resident": int(m["VmRSS"]), "addresses": int(m["VmSize"]), "most": [int(m["VmPeak"]), int(m["VmHWM"])], "rollup": roll, "objects": sum(c.values()), "types": dict(c.most_common(400))}


def caches():
    """Odoo's caches of each registry: how many entries, and the room."""
    from odoo.orm.registry import Registry
    return {db: {"templates code": len(r._template_code__)} | {n: [len(c), getattr(c, "count", None)] for n, (_, c) in r.registry_caches__.items()} for db, r in Registry.registries.items()}


def holders(grown, own, deep=3):
    """For three objects of each class that has grown the most: what refers to them, some levels up. For a minute at most: each question goes through the whole memory."""
    end = time.time() + 60

    def show(o):
        t = f"{type(o).__module__}.{type(o).__qualname__}"
        if type(o) is dict: return f"{t} of {len(o)}: {[str(k)[:40] for k in list(o)[:6]]}"
        if type(o) in (list, tuple, set, frozenset, collections.deque): return f"{t} of {len(o)}"
        if hasattr(o, "f_code"): return f"{t} {o.f_code.co_qualname}:{o.f_lineno}"
        return f"{t} {getattr(o, '__qualname__', '')}"

    def up(o, n, skip):
        if not n: return []
        if time.time() > end: return ['no time left']
        above = gc.get_referrers(o); skip = skip | {id(above), id(sys._getframe())}
        above = [x for x in above if id(x) not in skip and x is not o and type(x).__name__ not in ("frame", "list_iterator")][:3]
        return [[show(x), up(x, n - 1, skip)] for x in above]
    out = {}
    for name in grown:
        them = [o for o in gc.get_objects() if f"{type(o).__module__}.{type(o).__qualname__}" == name]; pick = [them[len(them) * k // 4] for k in (1, 2, 3)] if len(them) > 3 else them
        del them; out[name] = [[show(o), up(o, deep, own | {id(pick)})] for o in pick]
    return out


last = {}
def tell(*_):
    """What it needs must not be refused by Odoo's limit of addresses, which is lifted meanwhile; and nothing is raised in the test that the signal interrupts."""
    p = f"{os.environ['PROBE']}.{os.getpid()}"; old = resource.getrlimit(resource.RLIMIT_AS); r = {"at": time.time(), "stats before": gc.get_stats(), "count before": gc.get_count(), "threshold": gc.get_threshold()}

    def write():
        with open(p + ".tmp", "w") as f: f.write(json.dumps(r))
        os.rename(p + ".tmp", p + ".part")

    def blocks():  # CENSUS: the directory tests/speed/census: every block of memory (LeanPython only)
        if where := os.environ.get("CENSUS"):
            sys.path.insert(0, where); import census, ctypes; usual = ctypes.CDLL; ctypes.CDLL = ctypes.PyDLL  # keeps the turn: a thread that allocates meanwhile crashes the process
            try: r["blocks"] = census.dump(p + ".census")
            finally: ctypes.CDLL = usual; sys.path.remove(where)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (old[1], old[1])); r["before"] = count(); r["collected"], r["seconds"] = [], []
        for _ in range(3): t = time.time(); r["collected"].append(gc.collect()); r["seconds"].append(time.time() - t)
        r["after"] = count(); r |= {"garbage": len(gc.garbage), "stats": gc.get_stats(), "caches": caches()}; write(); blocks(); now = r["after"]["types"]
        if last: r["held"] = holders(sorted(now, key=lambda k: last.get(k, 0) - now[k])[:6], {id(last), id(now), id(r)})
        last.clear(); last.update(now)
    except BaseException as e: r["error"] = traceback.format_exc()
    finally: resource.setrlimit(resource.RLIMIT_AS, old)
    write(); os.rename(p + ".part", p)


signal.signal(signal.SIGRTMIN + 3, tell)
if os.environ.get("PROBE_END"): atexit.register(tell)  # at the end only: to count takes time, and the tests with a browser have delays
sys.path.insert(0, os.environ["ODOO"])
import odoo.cli  # what odoo-bin does; sys.argv[0] stays this file, which the server starts again for its evented process
odoo.cli.main()
