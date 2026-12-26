# source archives of packages from PyPI, checked by their sha256, each unpacked in a directory of its own
import concurrent.futures as cf, hashlib, json, os, sys, tarfile, urllib.request
D = os.path.abspath(os.environ.get("PURE", "."))
def one(n):
    try:
        j = json.load(urllib.request.urlopen(f"https://pypi.org/pypi/{n}/json", timeout=60))
        u = next(u for u in j["urls"] if u["packagetype"] == "sdist" and u["url"].endswith(".tar.gz"))
        b = urllib.request.urlopen(u["url"], timeout=120).read()
        if hashlib.sha256(b).hexdigest() != u["digests"]["sha256"]: return n, "bad sum"
        f = f"{D}/sd/{n}.tar.gz"; open(f, "wb").write(b)
        os.makedirs(f"{D}/src/{n}", exist_ok=True)
        with tarfile.open(f) as t: t.extractall(f"{D}/src/{n}", filter="data")
        r = f"{D}/src/{n}/" + os.listdir(f"{D}/src/{n}")[0]
        return n, j["info"]["version"], [x for x in os.listdir(r) if "test" in x.lower()], len(b) >> 10
    except Exception as e: return n, repr(e)
with cf.ThreadPoolExecutor(6) as ex:
    for r in ex.map(one, sys.argv[1:]): print(*r)
