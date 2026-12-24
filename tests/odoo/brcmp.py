"""brcmp.py DIR_A DIR_B: what the browser saw differently (result.json of browser.js)"""
import json, sys
a, b = (json.load(open(d + "/result.json")) for d in sys.argv[1:3]); x, y = a["steps"], b["steps"]; same = 0
for k in x | y:
    if x.get(k) == y.get(k): same += 1
    else: print("==", k, "\n   A", str(x.get(k))[:260], "\n   B", str(y.get(k))[:260])
print(f"{same} of {len(x | y)} steps alike; {a['seconds']} s, {b['seconds']} s; errors of the pages: {len(a['errors'])}, {len(b['errors'])}")
