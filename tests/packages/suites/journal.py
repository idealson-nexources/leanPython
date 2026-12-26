"""A plugin of pytest for suite.py: each test that starts and each result, written at once, so that a crash loses nothing. A test that has a result is not run again."""
import os
P = os.environ["JOURNAL"]


def put(*a):
    with open(P, "a") as h: h.write("\t".join(map(str, a)) + "\n")


def name(n): return n.encode("ascii", "backslashreplace").decode().replace("\t", "\\t").replace("\n", "\\n")


def pytest_collection_modifyitems(config, items):
    done = set()
    if os.path.exists(P):
        with open(P) as h: done = {l.split("\t")[1] for l in h if l[0] in "RX"}  # closed: some suites look for files left open
    items[:] = [i for i in items if name(i.nodeid) not in done]


def pytest_runtest_logstart(nodeid, location): put("S", name(nodeid))


def pytest_runtest_logreport(report):
    o = report.outcome
    if hasattr(report, "wasxfail"): o = "xfailed" if report.skipped else "xpassed"
    if report.when == "call" or o != "passed": put("R", name(report.nodeid), "error" if report.when != "call" and o == "failed" else o)


def pytest_sessionfinish(session): put("E", "end")
