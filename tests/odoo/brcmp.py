"""brcmp.py DIR_A DIR_B: what the browser saw differently (result.json of browser.js)"""
import json, sys
a, b = (json.load(open(d + "/result.json")) for d in sys.argv[1:3]); x, y = a["steps"], b["steps"]; same = 0
for k in x | y:
    if x.get(k) == y.get(k): same += 1
    else: print("==", k, "\n   A", str(x.get(k))[:260], "\n   B", str(y.get(k))[:260])
bad = [sorted(k for k, v in z.items() if str(v).startswith("FAILED")) for z in (x, y)]
if any(bad): print("steps that failed (alike or not): A", bad[0], "B", bad[1])
print(f"{same} of {len(x | y)} steps alike, failed {len(bad[0])}, {len(bad[1])}; {a['seconds']} s, {b['seconds']} s; errors of the pages: {len(a['errors'])}, {len(b['errors'])}")
