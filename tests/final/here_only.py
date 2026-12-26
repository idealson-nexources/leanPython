#!/usr/bin/env python3
"""The tests that fail with LeanPython and not with CPython, by reason:   here_only.py OUT KNOWN     (OUT: the folder of measure.sh; KNOWN: known.txt of the version)"""
import collections, json, re, sys

out, known = sys.argv[1:]
read = lambda f: {(r := json.loads(l))["name"]: r for l in open(f)}
ours, cpython = read(out + "/our.jsonl"), read(out + "/cpy.jsonl")
reasons = [(re.compile(q[0].strip()), q[-1]) for q in (l.strip().split(" | ") for l in open(known) if " | " in l and l[0] != "#")]
tests = lambda r: {x[1].split(" ")[0] for x in r["bad"]}
by = collections.defaultdict(list)
for n, r in ours.items():
    for t in sorted(tests(r) - tests(cpython[n])): by[next((w for k, w in reasons if k.search(t)), "NO LINE")].append(t.removeprefix("test."))
print(sum(map(len, by.values())), "tests that fail here only, by reason")
for w, t in sorted(by.items(), key=lambda x: -len(x[1])): print(f"{len(t):3} {w}", *("       " + x for x in t), sep="\n")
