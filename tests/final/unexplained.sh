#!/bin/bash
# unexplained.sh OUT WT: gives the pass of the suite in OUT (final.py) to WT/tests/cpython/unexplained.py, in the form that it reads (that of test_cpython.sh): what no line of known.txt explains,
# less what fails with CPython too in the same suite (OUT/cpy.jsonl). Status 1 if something is left.
d=$(mktemp -d)
python3 - "$1" "$d" <<'P'
import json, re, sys
out, d = sys.argv[1:]
s = open(d + "/summary.txt", "w")
for l in open(out + "/our.jsonl"):
    r = json.loads(l); c = r["counts"]
    with open(f"{d}/{r['name']}.txt", "w") as f:
        for kind, test, why in r["bad"]:
            whole, _, rest = test.partition(" "); print(f"{kind}: {whole.rsplit('.', 1)[-1]} ({whole}) {rest}\n{why}", file=f)
    for x in r.get("broken") or []: print(f"NONE {r['name']} [{128 - x[1] if isinstance(x[1], int) and x[1] < 0 else x[1]}] {x[0]}", file=s)
    if c: print(f"RESULT {r['name']} run {c[0]} fail {c[1]} err {c[2]} skip {c[3]}", file=s)
    else: print(f"NONE {r['name']} [{r['code']}]", file=s)
P
python3 "$2/tests/cpython/unexplained.py" "$d" > "$d/said"; tail -n 1 "$d/said"
python3 - "$1" "$d" <<'P'
import json, re, sys
out, d = sys.argv[1:]
cpy = {t[1].split(" ")[0] for l in open(out + "/cpy.jsonl") for t in json.loads(l)["bad"]}
lines = open(d + "/said").read().splitlines()[:-1]
both = [l for l in lines if (m := re.search(r"\((test\.[^)\s]+)\)", l)) and m[1] in cpy]
left = [l for l in lines if l not in both]
print(len(both), "of these fail with CPython too in the same suite; left:", len(left)); print(*left, sep="\n"); sys.exit(bool(left))
P
r=$?; rm -r "$d"; exit $r
