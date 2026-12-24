#!/usr/bin/env python3
"""webcmp.py A B [n]   what the servers of A.json and B.json (made by web.py) answered differently"""
import difflib, json, re, sys
a, b = (json.load(open(x + ".json")) for x in sys.argv[1:3]); n = int(sys.argv[3]) if len(sys.argv) > 3 else 15
# what changes from one run of CPython to the next: the clock, addresses, keys, and the sample figures that Odoo draws at random
NOISE = [(r"\b[0-9a-f]{40}o\d+", "@csrf"), (r"0x[0-9a-f]{8,}", "@addr"), (r"\d{4}-\d\d-\d\d \d\d:\d\d", "@time"), (r"\d\d/\d\d/\d{4} \d+:\d\d:\d\d [AP]M", "@time"), (r'(name=\\?"csrf_token\\?" @=)\\?"\w+\\?"', r"\1@"),
  (r'(\\?"(?:duration|start_remaining|session_identifier)\\?": )(?:\\?"[^"]*"|[\d.]+(?:@hex)?|\d*\.@hex)', r"\1@"), (r'(\\+"y\\+": )-?[\d.]+', r"\1@")]
def clean(v):
    if isinstance(v, str):
        for r, w in NOISE: v = re.sub(r, w, v)
    return [clean(i) for i in v] if isinstance(v, list) else v
x, y = ({k: clean(v) for k, v in d["answers"].items()} for d in (a, b)); ks = list(x) + [k for k in y if k not in x]; d = [k for k in ks if x.get(k) != y.get(k)]
print(len(ks) - len(d), "of", len(ks), "answers alike;", round(sum(a["times"].values())), "s,", round(sum(b["times"].values())), "s")
def words(v): return json.dumps(v, sort_keys=True).replace(",", ",\n").replace("\\n", "\n").split("\n")
for k in d[:n]:
    print("==", k[:150])
    if k not in x or k not in y: print("   only in", "B" if k not in x else "A"); continue
    for l in [l for l in difflib.unified_diff(words(x[k]), words(y[k]), lineterm="", n=0) if not l.startswith(("---", "+++", "@@"))][:6]: print("  ", l[:200])
kinds = {}
for k in d: kinds[k.split(" ")[0]] = kinds.get(k.split(" ")[0], 0) + 1
print("differences by kind:", kinds)
