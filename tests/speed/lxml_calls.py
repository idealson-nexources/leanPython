"""Small calls of an extension module: what Odoo asks of lxml for its views, in microseconds of processor time for one node or one call, best of 9, against CPython.

  lxml_calls.py BIN [REGEX]           CPYTHON=… names the other interpreter (python3.12); REGEX: only the cases whose name matches

lxml comes from .lake/speed/sites/lxml (SPEED_DIR), the same files for both:  python3.12 -m pip install --target .lake/speed/sites/lxml lxml
For the instructions of one call:  SITE=.lake/speed/sites/lxml objects.py -f BIN "from lxml import etree; n = etree.fromstring('<a><b/></a>')[0]||n.getparent()"
"""
import copy, json, os, re, subprocess, sys, time

ROWS = 60
ARCH = "<form string='Order'><header><button name='confirm' type='object'/></header><sheet>" + "".join(
    f"<group name='g{i}'><field name='f{i}' invisible='state == {i}' options=\"{{'a': {i}}}\"/>text {i}<span class='o c{i}'>label {i}</span></group>" for i in range(ROWS)) + "</sheet></form>"


def cases(etree):
    """name: what to do, how many nodes or calls that makes"""
    root = etree.fromstring(ARCH); nodes = list(root.iter()); fields = [n for n in nodes if n.tag == "field"]; find = etree.XPath("//field[@name=$name]"); n, f = len(nodes), len(fields)

    def walk(*tag):
        for _ in root.iter(*tag): pass

    def children(n):
        for c in n: children(c)

    def sets():
        for n in fields: n.set("readonly", "1")

    def attribs():
        for n in fields:
            a = n.attrib
            if "readonly" in a: a.pop("readonly")
            else: a["readonly"] = "1"

    def move():
        g = etree.Element("group")
        for _ in range(50): g.append(etree.SubElement(g, "field", name="x", string="y"))
        for c in list(g): g.remove(c)

    return {
        "iter": (walk, n), "iter with a tag": (lambda: walk("field"), f), "children": (lambda: children(root), n), "tag": (lambda: [n.tag for n in nodes], n),
        "text and tail": (lambda: [(n.text, n.tail) for n in nodes], n), "get": (lambda: [n.get("name") for n in nodes], n), "get, not there": (lambda: [n.get("nothing") for n in nodes], n),
        "set": (sets, f), "attrib": (attribs, f), "dict(attrib)": (lambda: [dict(n.attrib) for n in fields], f), "getparent": (lambda: [n.getparent() for n in nodes], n),
        "xpath": (lambda: root.xpath("//field[@invisible]"), 1), "XPath with a variable": (lambda: find(root, name="f30"), 1), "iterfind": (lambda: list(root.iterfind(".//field")), f),
        "make and move": (move, 50), "deepcopy": (lambda: copy.deepcopy(root), 1), "tostring": (lambda: etree.tostring(root), 1), "tostring, str": (lambda: etree.tostring(root, encoding="unicode"), 1),
        "fromstring": (lambda: etree.fromstring(ARCH), 1)}


def measure(want):
    from lxml import etree
    out = {}
    for name, (f, per) in cases(etree).items():
        if not re.search(want, name): continue
        n, best = 1, 0
        while best < .02:
            n *= 3; t = time.process_time()
            for _ in range(n): f()
            best = time.process_time() - t
        for _ in range(8):
            t = time.process_time()
            for _ in range(n): f()
            best = min(best, time.process_time() - t)
        out[name] = best / n / per * 1e6
    return out


if __name__ == "__main__":
    if sys.argv[1:2] == ["--measure"]: print(json.dumps(measure(sys.argv[2]))); sys.exit()
    if not 2 <= len(sys.argv) <= 3: sys.exit(__doc__)
    from count import DIR, ENV, binary
    if not (DIR / "sites/lxml").is_dir(): sys.exit(f"no {DIR / 'sites/lxml'}\n{__doc__}")
    env = ENV | {"PYTHONPATH": str(DIR / "sites/lxml")}; b = [binary(os.environ.get("CPYTHON", "python3.12")), binary(sys.argv[1])]; want = sys.argv[2] if len(sys.argv) > 2 else ""
    c, l = (json.loads(subprocess.run([x, "-W", "ignore", os.path.abspath(__file__), "--measure", want], env=env, stdout=subprocess.PIPE, text=True, check=True).stdout) for x in b)
    print(f"{'microseconds':24}{'CPython':>9}{'LeanPython':>12}{'ratio':>7}")
    for k in c: print(f"{k:24}{c[k]:9.2f}{l[k]:12.2f}{l[k] / c[k]:7.1f}")
