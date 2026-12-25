"""Runs odoo-bin; at SIGRTMIN+3 (Odoo has SIGUSR1 and 2) the process writes to $PROBE.PID what it holds: resident memory, objects known to the collector by type, before and after gc.collect().
Stands in the place of odoo-bin (evented.py with PROBE set), because the server starts its evented process with the same program; Odoo's sources are left alone."""
import collections, gc, json, os, re, signal, sys, time


def count():
    c = collections.Counter(type(o).__module__ + "." + type(o).__qualname__ for o in gc.get_objects())
    return {"resident": int(re.search(r"VmRSS:\s+(\d+)", open("/proc/self/status").read())[1]), "objects": sum(c.values()), "types": dict(c.most_common(400))}


def tell(*_):
    a = count(); t = time.time(); n = gc.collect(); r = {"before": a, "collected": n, "seconds": time.time() - t, "after": count(), "garbage": len(gc.garbage), "stats": gc.get_stats()}
    p = f"{os.environ['PROBE']}.{os.getpid()}"; open(p + ".tmp", "w").write(json.dumps(r)); os.rename(p + ".tmp", p)


signal.signal(signal.SIGRTMIN + 3, tell); sys.path.insert(0, os.environ["ODOO"])
import odoo.cli  # what odoo-bin does; sys.argv[0] stays this file, which the server starts again for its evented process
odoo.cli.main()
