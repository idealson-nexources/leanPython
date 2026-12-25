"""memory.py PLAIN LIMITED CPY: what memory.sh found, from the folder of the pass without a limit, that of the pass with one, and CPython's results without one."""
import collections, glob, json, os, re, sys
plain, limited, reference = sys.argv[1:]
load = lambda f: {(r := json.loads(l))["name"]: r for l in open(f)}
P, O, C, R = load(plain + "/our.jsonl"), load(limited + "/our.jsonl"), load(limited + "/cpy.jsonl"), load(reference)
BAD = re.compile(r"INTERNAL PANIC[^\n]*|PANIC at[^\n]*|uncaught exception[^\n]*|terminate called[^\n]*|Fatal Python error[^\n]*|Segmentation fault|SIGSEGV|SIGABRT|SIGILL|SIGBUS|returned? (?:non-zero exit status )?-(?:6|11|4|7)\b")
def signs(folder, tag, name):
    c = collections.Counter()
    for f in glob.glob(glob.escape(f"{folder}/{tag}/{name}.") + "*"):
        # `test_ast.txt` and `test_ast.Class.txt`, but not `test_ast.test_x.txt`, another part
        if f.endswith(".txt") and not re.match(r"test_", os.path.basename(f)[len(name) + 1:]):
            for m in BAD.findall(open(f, errors="replace").read()): c[m[:110]] += 1
    return c
code = lambda r: "no result" if r is None else r["code"] if r["counts"] is not None and not r.get("broken") else f"{r['code']} {[(b[0], b[1]) for b in r.get('broken') or []] or r.get('last', '')[:120]}"
died = lambda r: r is None or r["counts"] is None or bool(r.get("broken")) or str(r.get("first", "")).startswith("-")
names = lambda r: {t[1].split(" ")[0]: t[2] if len(t) > 2 else "" for t in (r or {}).get("bad", [])}
print("## A signal, a panic or no result, where CPython has none"); n = 0
for k in sorted(P):
    o, c = O.get(k), C.get(k); s = signs(limited, "our", k) - signs(plain, "our", k) - signs(limited, "cpy", k)
    if died(o) and not died(P[k]) or s:
        n += 1; print(f"- {k}: ours {code(o)}; CPython {code(c)}"); [print(f"    {m} x{q}") for m, q in s.most_common(4)]
print(f"{n} parts\n\n## Fails with the limit only, and with CPython does not"); t = n = 0
for k in sorted(P):
    x = {a: m for a, m in names(O.get(k)).items() if a not in names(P[k]) and a not in names(C.get(k))}
    if x: n += 1; t += len(x); print(f"- {k}: {len(x)}"); [print(f"    {a.split('.')[-1]}: {m[:140]}") for a, m in list(x.items())[:4]]
print(f"{t} tests of {n} parts\n\n## For comparison: CPython with the limit"); y = {k: v for k in sorted(R) if (v := len(names(C.get(k)).keys() - names(R[k]).keys())) or died(C.get(k)) and not died(R[k])}
print(f"{sum(y.values())} tests of {len(y)} parts fail or have no result only with the limit:", " ".join(f"{k} {v}" for k, v in y.items()))
