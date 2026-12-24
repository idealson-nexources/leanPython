"""two.py A B: what differs between two passes of the same suite (folders of final.py): failures, skips, numbers of tests."""
import json, sys
def load(d): return {(r := json.loads(l))["name"]: r for l in open(d + "/our.jsonl")}
a, b = load(sys.argv[1]), load(sys.argv[2])
base = lambda t: t.split(" ")[0]
n = same = 0
for name in sorted(set(a) & set(b)):
    x, y = a[name], b[name]
    n += 1
    fx, fy = ({base(t[1]): t[2] if len(t) > 2 else "" for t in r["bad"]} for r in (x, y))
    sx, sy = ({t[0]: t[1] for t in r["skips"]} for r in (x, y))
    out = [f"   {w} {t}: {m[:200]}" for w, p, q in (("only in the first ", fx, fy), ("only in the second", fy, fx)) for t, m in p.items() if t not in q]
    out += [f"   skipped {w} {t}: {m[:120]}" for w, p, q in (("only in the first ", sx, sy), ("only in the second", sy, sx)) for t, m in p.items() if t not in q]
    if x["counts"] != y["counts"] or x["code"] != y["code"]: out.insert(0, f"   {x['code']} {x['counts']} -> {y['code']} {y['counts']}")
    if out: print(name, f"{x['seconds']} s, {y['seconds']} s"); print("\n".join(out))
    else: same += 1
print(f"{n} parts in both, {same} the same; seconds: {sum(a[k]['seconds'] for k in a if k in b)} and {sum(r['seconds'] for r in b.values())}")
