"""pairs.py ROUNDS A B…: programs of the interpreter compared in processor time, on the 64 programs of programs.py.

Each program runs alone, with A, B… one just after the other (another first in each round), so that a noisy moment falls on all; the least time of the
rounds counts. A runs twice, the second time as `control`: what separates it from itself is the error of the measure. About 2 minutes a round and three binaries.
"""
import json, math, os, pathlib, re, subprocess, sys, tempfile, time
if len(sys.argv) < 4: sys.exit(__doc__)
R, bins = int(sys.argv[1]), sys.argv[2:]; W = bins + ["control"]; exe = {b: b for b in bins} | {"control": bins[0]}
HERE = pathlib.Path(__file__).resolve().parents[1]; P = (HERE / "programs.py").read_text(); S = (HERE / "speed.py").read_text()
# the measure in processor time of speed.py (`time64`)
body = S[S.index('src = src[:a] + """') + 19:]; body = body[:body.index('"""')]; a, b = P.index("def T("), P.index("import json,pickle")
src = P[:a] + body % ("0.03", "0.03") + P[b:]
env = {k: v for k, v in os.environ.items() if not k.startswith(("LEANPYTHON", "PYTHON", "MIMALLOC"))} | {"PYTHONHASHSEED": "0"}
with tempfile.TemporaryDirectory() as d:
    f = d + "/programs.py"; pathlib.Path(f).write_text(src)
    run = lambda w, *n: [l.split() for l in subprocess.run([exe[w], f, *n], env=env, capture_output=True, text=True, check=True).stdout.splitlines()]
    names = [n for n, _ in run(bins[0])]; T = {w: {n: [] for n in names} for w in W}
    for w in W: run(w, names[0])
    for i in range(R):
        t = time.time()
        while os.getloadavg()[0] >= 1.3 and time.time() - t < 900: time.sleep(5)
        k = i % len(W)
        for n in names:
            for w in W[k:] + W[:k]: T[w][n].append(float(run(w, n)[0][1]))
if os.environ.get("JSON"): pathlib.Path(os.environ["JSON"]).write_text(json.dumps(T))
m = {w: {n: min(T[w][n]) for n in names} for w in W}
for w in W[1:]:
    r = sorted((m[w][n] / m[bins[0]][n], n) for n in names)
    print(f"{w}: {math.exp(sum(math.log(q) for q, _ in r) / len(r)):.3f} of {bins[0]}, from {r[0][0]:.2f} to {r[-1][0]:.2f}; above 1.02:", " ".join(f"{n} {q:.2f}" for q, n in r[::-1] if q > 1.02) or "none")
