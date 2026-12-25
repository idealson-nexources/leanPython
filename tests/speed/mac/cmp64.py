import sys, math
def load(p): return {l.split("\t")[0]: tuple(map(int, l.split("\t")[1:])) for l in open(p)}
c, l = load(sys.argv[1]), load(sys.argv[2]); g = [0, 0]; rows = []
for n in c:
    if n not in l: print("absent", n); continue
    r = [max(l[n][k], 1) / max(c[n][k], 1) for k in (0, 1)]; rows.append((r[1], r[0], n, c[n][1], l[n][1]))
for k in (0, 1): g[k] = math.exp(sum(math.log(r[1 - k]) for r in rows) / len(rows))
print(f"{len(rows)} programs: instructions {g[0]:.2f}, cycles {g[1]:.2f}")
for r in sorted(rows, reverse=True): print(f"{r[2]:14} cycles {r[0]:6.2f}  instr {r[1]:6.2f}   {r[3]:>12,} -> {r[4]:>12,}")
