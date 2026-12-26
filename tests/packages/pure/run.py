"""run.py c|l JOBS [package …]: a package's own tests with the interpreter of the venv; res/PACKAGE.c|l.json has the outcome of each test"""
import concurrent.futures as cf, json, os, shutil, subprocess, sys, time, xml.etree.ElementTree as ET
D = os.path.abspath(os.environ.get("PURE", ".")); W = sys.argv[1]
# where the tests are, when it is not "tests"; options
AT = {"sortedcontainers": None, "toolz": "-pyargs toolz", "mpmath": "mpmath", "docutils": "test", "jsonschema": "jsonschema", "beautifulsoup4": "bs4", "networkx": "networkx",
      "typing_extensions": "src/test_typing_extensions.py", "pluggy": "testing", "urllib3": "test", "parso": "test", "jedi": "test", "simplejson": "simplejson", "tabulate": "test",
      "multipledispatch": "multipledispatch/tests", "dill": "dill/tests", "cloudpickle": "tests", "python-dateutil": "tests", "ply": "test", "immutabledict": "tests"}
SKIP = {"click": ["-k", "not stress"], "python-dateutil": ["-W", "ignore"], "multipledispatch": ["--import-mode=importlib"], "markdown": ["-o", "filterwarnings=default", "-W", "ignore"], "urllib3": ["--ignore=test/with_dummyserver", "--ignore=test/contrib"]}
def one(p):
    s = f"{D}/src/{p}"; r = f"{s}/{sorted(os.listdir(s))[0]}"; w = f"{D}/work.{W}/{p}"; shutil.rmtree(w, True); shutil.copytree(r, w, symlinks=True)
    at = AT.get(p, "tests")
    if at is None or not (at.startswith("-") or os.path.exists(f"{w}/{at}")): return p, "no tests", 0
    x = f"{D}/res/{p}.{W}.xml"
    if os.path.exists(x): os.remove(x)
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")} | {"PYTHONHASHSEED": "0", "LEANPYTHON_CACHE": f"{D}/cache", "HOME": f"{D}/home.{W}", "PATH": f"{D}/{W}/bin:" + os.environ["PATH"]}
    os.makedirs(env["HOME"], exist_ok=True); t = time.time()
    args = at.replace("-pyargs", "--pyargs").split()
    q = subprocess.run(["timeout", "-k", "5", os.environ.get("T", "400"), f"{D}/{W}/bin/python", "-m", "pytest", "-q", "-p", "no:cacheprovider", "--timeout=120", "--continue-on-collection-errors", "-o", "addopts=", "-o", "junit_family=xunit1", "-o", "asyncio_default_fixture_loop_scope=function", f"--junitxml={x}", *SKIP.get(p, []), *args],
                       cwd=w, env=env, stdin=subprocess.DEVNULL, stdout=open(f"{D}/res/{p}.{W}.txt", "wb"), stderr=subprocess.STDOUT)
    t = time.time() - t; r = {}
    try:
        for c in ET.parse(x).iter("testcase"):
            k = f"{c.get('classname')}::{c.get('name')}"; o = "ok"
            for e in c:
                if e.tag in ("failure", "error", "skipped"): o = e.tag if o == "ok" else o
            while k in r: k += "'"
            r[k] = o
    except Exception as e: return p, f"status {q.returncode}, no result: {e!r}", t
    json.dump(r, open(f"{D}/res/{p}.{W}.json", "w")); n = lambda o: sum(v == o for v in r.values())
    return p, f"status {q.returncode}: {n('ok')} pass, {n('skipped')} skipped, {n('failure')} fail, {n('error')} errors", t
if __name__ == "__main__":
    ps = sys.argv[3:] or sorted(os.listdir(f"{D}/src"))
    with cf.ThreadPoolExecutor(int(sys.argv[2])) as ex:
        for p, m, t in ex.map(one, ps): print(f"{p}: {m}, {t:.0f} s", flush=True)
