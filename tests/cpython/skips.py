"""Tests that CPython runs and we skip: skips.py OURS THEIRS, two folders of outputs of run.py, one file for each test file (with or without .txt).
Our skips by reason, less those of CPython, then the files they are in."""
import collections
import os
import re
import sys


def read(folder):
    found = {}
    for name in sorted(os.listdir(folder)):
        text = open(os.path.join(folder, name), errors="replace").read()
        skips = re.findall(r"^SKIP (.*?) \| (.*)$", text, re.M)
        if not (result := re.search(r"^RESULT \S+ run (\d+)", text, re.M)):
            skips = None
        found[name.removesuffix(".txt")] = (skips, int(result[1]) if result else 0)
    return found


ours, theirs = read(sys.argv[1]), read(sys.argv[2])
reasons, files, unknown = collections.Counter(), collections.defaultdict(collections.Counter), []
for name, (skips, _) in ours.items():
    other = theirs.get(name, (None, 0))[0]
    if skips is None or other is None:
        unknown.append(name)
        continue
    # a class or a module skipped as a whole counts once in both
    left = collections.Counter(i for i, _ in skips) - collections.Counter(i for i, _ in other)
    for test, reason in skips:
        if left[test] > 0:
            left[test] -= 1
            reasons[reason[:100]] += 1
            files[name][reason[:60]] += 1
print("skipped by us only:", reasons.total(), "in", len(files), "files; without a result on one side:", len(unknown), *unknown)
for reason, n in reasons.most_common():
    print(f"{n:6} {reason}")
print()
for name, c in sorted(files.items(), key=lambda x: -x[1].total()):
    print(f"{c.total():6} {name}:", "; ".join(f"{r} ({n})" for r, n in c.most_common(4)))
less = [(n, a[1], theirs[n][1]) for n, a in ours.items() if n in theirs and a[0] is not None and theirs[n][0] is not None and a[1] < theirs[n][1]]
print("\nfewer tests found than CPython finds:", *(f"{n} {a}/{b}" for n, a, b in less))
