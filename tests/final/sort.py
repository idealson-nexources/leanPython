"""Sort the differences of a pass: what must be explained, first.

  OUT=folder sort.py [part...]      what final.py ran in OUT, against CPython and against the rehearsal

1. failures without a reason in known.txt; a repair that did not hold says whose it is (repaired.txt in FINAL_WORK, optional: kind | regular expression | who | what), the others say whether the rehearsal had them
2. failures that a reason of known.txt covers but that the rehearsal did not have: an old reason may hide a new fault
3. parts without a result, and tests skipped here only, that the rehearsal did not have or that a repair should have ended
4. reasons that nothing used, among the parts that ran: to be taken out if the lot that landed explains it
BASE: folder of the earlier pass (default: the rehearsal). Nothing is written."""
import json, os, re, sys
import final

BASE = os.environ.get("BASE", final.S + "/rehearsal")


def rows(folder):
    keep, final.OUT = final.OUT, folder
    try: return final.load("our"), final.load("cpy"), {(r["exe"], r["test"]): r for r in final.load_slow()}
    finally: final.OUT = keep


def repaired():
    out = []
    if not os.path.exists(final.S + "/repaired.txt"): return out
    for l in open(final.S + "/repaired.txt"):
        if l.strip() and not l.startswith("#"):
            kind, rest = l.strip().split(" | ", 1)
            p, who, what = rest.rsplit(" | ", 2)
            out.append((kind, re.compile(p), who, what))
    return out


# skipped here and not by CPython, and it is right: part -> why
EXPECTED = {
    "test_perf_profiler": "limit in the README: `perf` cannot show Python functions; skipped as on a platform without that support (failed in the rehearsal)",
    "test_idle": "CPython's build here has no `_tkinter` and skips the whole file; ours runs it, but for what needs a display",
}


def bare(text):
    """A reason without what changes from one pass to the next: the folders."""
    return re.sub(r"/[\w./-]*/", "", text)[:60]


def main(only):
    ours, theirs, alone = rows(final.OUT)
    before, before_cpy, _ = rows(BASE)
    theirs = before_cpy | theirs
    rules, fixes = final.known(), repaired()
    hint = lambda kind, text: next((f"REPAIR THAT DID NOT HOLD: {who}: {what}" for k, p, who, what in fixes if k == kind and p.search(text)), None)
    used, ask, under, lost, skips, right = set(), [], [], [], [], []
    names = [n for n in final.parts() if n in ours and (not only or n in only)]
    for n in names:
        a, b, c = ours[n], theirs.get(n), before.get(n)
        alike = {final.base(x[1]) for x in b["bad"]} if b else set()
        had = {final.base(x[1]) for x in c["bad"]} if c else set()
        seen = set()
        for kind, test, *end in a["bad"]:
            t, end = final.base(test), end[0] if end else ""
            if t in alike or t in seen: continue
            seen.add(t)
            i = next((i for i, (p, _, _) in enumerate(rules) if p.search(test)), None)
            r = alone.get((a["exe"], t))
            if "TooSlow" in end and r and r["our"]["right"]: continue
            back = hint("fail", test)
            state = back or ("in the rehearsal too" if t in had else "not run then" if c is None else "NEW")
            if i is None: ask.append((not back, state, n, test, end))
            else:
                used.add(i)
                if t not in had: under.append((n, test, rules[i][1] + ": " + rules[i][2], end))
        if a["counts"] is None or a.get("broken"):
            for w, code, last in a.get("broken") or [["the whole file", a["code"], a["last"]]]:
                state = hint("lost", n) or ("in the rehearsal too" if c and (c["counts"] is None or c.get("broken")) else "NEW")
                lost.append((n, w, code, state, last))
        mine = final.only_ours(a["skips"], b["skips"]) if b and a["counts"] else []
        old = {(t, bare(w)) for t, w in final.only_ours(c["skips"], b["skips"])} if c and b else set()
        by = {}
        for t, w in mine:
            back = hint("skip", f"{n}: {w}")
            if back or (t, bare(w)) not in old: by.setdefault((back or "NEW", w[:140]), []).append(t)
        if n in EXPECTED and by: right.append((n, sum(map(len, by.values())), EXPECTED[n])); by = {}
        skips += [(n, s, w, ts) for (s, w), ts in by.items()]
        if b and b["counts"] and a["counts"] and a["counts"][0] < b["counts"][0] and not a.get("broken"):
            less = b["counts"][0] - a["counts"][0]
            if n in EXPECTED: right.append((n, less, EXPECTED[n]))
            elif not (c and b and c["counts"] and b["counts"][0] - c["counts"][0] >= less): lost.append((n, f"{less} tests fewer than CPython", a["code"], "NEW", a["last"]))
    log = lambda n: f"{final.OUT}/our/{n}.txt"
    print(f"{len(names)} parts of {len(final.parts())}; compared with {len(before)} of {BASE}\n")
    print(f"## 1. To be explained: {len(ask)}\n")
    for _, state, n, test, end in sorted(ask): print(f"- {test}\n    {state}\n    {end}\n    {log(n)}")
    print(f"\n## 2. Under a known reason, but not in the rehearsal: {len(under)}\n")
    for n, test, why, end in under: print(f"- {test}\n    {why}\n    {end}")
    print(f"\n## 3. Without a result: {len(lost)}; skipped here only, new: {sum(len(x[3]) for x in skips)}\n")
    for n, w, code, state, last in lost: print(f"- {n}, {w}: {code}: {state}\n    {last}\n    {log(n)}")
    for n, state, w, ts in skips: print(f"- {n}: {len(ts)} skipped: {w}\n    {state}\n    {', '.join(ts[:4])}")
    for n, k, w in right: print(f"- {n}: {k} skipped, expected: {w}")
    # a rule counts as run when a test of the suite that it names stood in a part that ran: known from the rehearsal
    print("\n## 4. Reasons that nothing used\n")
    for i, (p, kind, why) in enumerate(rules):
        if i in used: continue
        was = sorted({n for n, r in before.items() for x in r["bad"] if p.search(x[1])})
        ran = [n for n in was if n in names]
        if ran: print(f"- {kind}: {why}\n    {p.pattern}\n    failed in {', '.join(ran)} in the rehearsal, not now")
        elif not was and not only: print(f"- {kind}: {why}\n    {p.pattern}\n    not in the rehearsal either")
    gone = [(n, final.base(x[1])) for n in names if n in before for x in before[n]["bad"] if final.base(x[1]) not in {final.base(y[1]) for y in ours[n]["bad"]} and not (theirs.get(n) and final.base(x[1]) in {final.base(y[1]) for y in theirs[n]["bad"]})]
    print(f"\n## 5. Failures of the rehearsal that are gone: {len(set(gone))}\n")
    by = {}
    for n, t in sorted(set(gone)): by.setdefault(n, []).append(t.split(".")[-1])
    for n, ts in by.items(): print(f"- {n}: {len(ts)}: {', '.join(ts[:8])}{'…' if len(ts) > 8 else ''}")


if __name__ == "__main__": main(sys.argv[1:])
