"""Runs odoo-bin; at SIGRTMIN+3 (Odoo has SIGUSR1 and 2) the process writes to $PROBE.PID what it holds: resident memory, objects known to the collector by type, before and after gc.collect().
With PROBE_END it does so when it ends. Stands in the place of odoo-bin (evented.py and tests.py with PROBE set), because the server starts its evented process with the same program; Odoo's sources are left alone."""
import atexit, collections, gc, json, os, re, signal, sys, time


def count():
    c = collections.Counter(type(o).__module__ + "." + type(o).__qualname__ for o in gc.get_objects())
    m = dict(re.findall(r"(\w+):\s+(\d+) kB", open("/proc/self/status").read())); roll = dict(re.findall(r"(\w+):\s+(\d+) kB", open("/proc/self/smaps_rollup").read()))
    return {"resident": int(m["VmRSS"]), "addresses": int(m["VmSize"]), "most": [int(m["VmPeak"]), int(m["VmHWM"])], "rollup": roll, "objects": sum(c.values()), "types": dict(c.most_common(400))}


def tell(*_):
    a = count(); t = time.time(); n = gc.collect(); r = {"before": a, "collected": n, "seconds": time.time() - t, "after": count(), "garbage": len(gc.garbage), "stats": gc.get_stats()}
    p = f"{os.environ['PROBE']}.{os.getpid()}"; open(p + ".tmp", "w").write(json.dumps(r)); os.rename(p + ".tmp", p)


signal.signal(signal.SIGRTMIN + 3, tell)
if os.environ.get("PROBE_END"): atexit.register(tell)  # at the end only: to count takes time, and the tests with a browser have delays
sys.path.insert(0, os.environ["ODOO"])
import odoo.cli  # what odoo-bin does; sys.argv[0] stays this file, which the server starts again for its evented process
odoo.cli.main()
