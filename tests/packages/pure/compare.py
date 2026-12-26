"""compare.py [package …]: the tests whose outcome is not the same with CPython and with LeanPython; N= how many lines for each package"""
import glob, json, sys, os
D = os.path.abspath(os.environ.get("PURE", ".")) + "/res/"
for f in sorted(glob.glob(D + "*.l.json")):
    p = os.path.basename(f)[:-7]
    if sys.argv[1:] and p not in sys.argv[1:] or not os.path.exists(D + p + ".c.json"): continue
    l, c = json.load(open(f)), json.load(open(D + p + ".c.json")); d = [(k, c.get(k), l.get(k)) for k in c | l if c.get(k) != l.get(k)]
    if d: print(f"{p}: {len(c)} tests, {len(d)} differ"); [print("   ", *x) for x in d[:int(os.environ.get('N', 12))]]
