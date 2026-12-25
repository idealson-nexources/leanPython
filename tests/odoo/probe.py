"""Runs odoo-bin; at SIGRTMIN+3 (Odoo has SIGUSR1 and 2) the process writes to $PROBE.PID what it holds: resident memory, objects known to the collector by type, before and after gc.collect().
With PROBE_END it does so when it ends. Stands in the place of odoo-bin (evented.py and tests.py with PROBE set), because the server starts its evented process with the same program; Odoo's sources are left alone."""
import atexit, collections, gc, json, os, re, resource, signal, sys, time


def count():
    c = collections.Counter(f"{type(o).__module__}.{type(o).__qualname__}" for o in gc.get_objects())
    m = dict(re.findall(r"(\w+):\s+(\d+) kB", open("/proc/self/status").read())); roll = dict(re.findall(r"(\w+):\s+(\d+) kB", open("/proc/self/smaps_rollup").read()))
    return {"resident": int(m["VmRSS"]), "addresses": int(m["VmSize"]), "most": [int(m["VmPeak"]), int(m["VmHWM"])], "rollup": roll, "objects": sum(c.values()), "types": dict(c.most_common(400))}


def tell(*_):
    """What it needs must not be refused by Odoo's limit of addresses, which is lifted meanwhile; and nothing is raised in the test that the signal interrupts."""
    p = f"{os.environ['PROBE']}.{os.getpid()}"; old = resource.getrlimit(resource.RLIMIT_AS)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (old[1], old[1])); r = {}
        if where := os.environ.get("CENSUS"):  # the directory tests/speed/census: every block of memory, before anything is collected (LeanPython only)
            sys.path.insert(0, where); import census; r["blocks"] = census.dump(p + ".census"); sys.path.remove(where)
        r["before"] = count(); t = time.time(); r["collected"] = gc.collect(); r["seconds"] = time.time() - t; r |= {"after": count(), "garbage": len(gc.garbage), "stats": gc.get_stats()}
    except BaseException as e: r["error"] = repr(e)
    finally: resource.setrlimit(resource.RLIMIT_AS, old)
    with open(p + ".tmp", "w") as f: f.write(json.dumps(r))
    os.rename(p + ".tmp", p)


signal.signal(signal.SIGRTMIN + 3, tell)
if os.environ.get("PROBE_END"): atexit.register(tell)  # at the end only: to count takes time, and the tests with a browser have delays
sys.path.insert(0, os.environ["ODOO"])
import odoo.cli  # what odoo-bin does; sys.argv[0] stays this file, which the server starts again for its evented process
odoo.cli.main()
