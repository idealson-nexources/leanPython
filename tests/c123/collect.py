#!/usr/bin/env python3
"""collect.py CORPUS ENGINE PLATFORM RUN DIRECTORY: the records of one run of pilot.sh as lines for P.jsonl or C.jsonl. A case that misses an observation, its end
or a normal exit is `failed`, never left out."""
import json, os, sys
corpus, engine, platform, run, top = sys.argv[1:]
m = json.load(open(corpus + "/manifest.json")); cases = [json.loads(l) for l in open(corpus + "/cases.jsonl")]
for mode in "isolated", "odoo":
    for case in cases:
        if mode not in case["modes"]: continue
        base = os.path.join(top, case["case"] if mode == "isolated" else "odoo"); end = json.load(open(base + ".end"))
        records = [json.loads(l[5:]) for l in open(base + ".out", encoding="utf-8") if l.startswith("C123 ")]
        mine = [r for r in records if r["case"] == case["case"] and r["mode"] == mode]
        seen = {}
        for r in mine:
            if r["event"] == "obs":
                assert (r["step"], r["observable"]) not in seen, "twice"
                seen[r["step"], r["observable"]] = r["value"]
        want = [(o["step"], o["observable"]) for o in case["observations"]]
        closed = [r["observations"] for r in mine if r["event"] == "end"] == [len(want)] and list(seen) == want
        good = closed and end["code"] == 0 and end["end_mark"] == "yes"
        for o in case["observations"]:
            key = o["step"], o["observable"]
            print(json.dumps({"corpus": "v1", "corpus_sha256": m["corpus_sha256"], "input_hash": m["cases"][case["case"]]["input_hash"], "case": case["case"], "mode": mode, "step": key[0],
                "observable": key[1], "role": o["role"], "platform": platform, "run": int(run), "engine": engine, "interpreter_sha256": end["interpreter_sha256"],
                "status": "ok" if good and key in seen else "failed", "end": end["end"], "value": seen.get(key)}, ensure_ascii=False))
