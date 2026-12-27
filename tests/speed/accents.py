"""Large texts that are not ASCII, apart from the 64 programs of `programs.py` (their mean stays comparable): what is asked of every text that is made (has it a mark?)
is seen here and nowhere else. `count.py` and the tools beside it run this file as they do the other: accents.py [name ...]"""
import gc, json, os, sys
def T(name, f, k=1):
    f(); gc.collect(); r = []
    for g in (lambda: None), f:
        sys.stdout.flush()
        p = os.fork()
        if not p:
            g(); os._exit(0)
        os.waitpid(p, 0); r.append(p)
    print(name, *r, flush=True)
line = "Été à la mer, où l’œuvre naît : %d — déjà vu.\n"
text = "".join(line % i for i in range(3600)); lines = text.splitlines(True); other = text[:-1] + "!"; raw = text.encode(); west = "Été à la mer, déjà vu.\n" * 7000
def loop(): return [text.find("absent", i * 1000) for i in range(20)]
def pieces(): return [l.strip().replace("à", "a") for l in text.splitlines()]
for name, f in {
    "a.json": lambda: json.loads(json.dumps(lines, ensure_ascii=False)), "a.sort": lambda: sorted(lines[::-1]), "a.pieces": pieces, "a.split": lambda: text.split(" "),
    "a.fstring": lambda: [f"{text}|{i}" for i in range(20)], "a.percent": lambda: ["%s%s" % (text, i) for i in range(20)], "a.add": lambda: [(text + "x") == other for _ in range(20)],
    "a.join": lambda: "".join(lines), "a.starts": lambda: [l.startswith("Été") for l in lines], "a.find": loop, "a.slice": lambda: [text[i:-9] for i in range(20)],
    "a.upper": lambda: text.upper(), "a.encode": lambda: text.encode(), "a.decode": lambda: raw.decode(), "a.latin1": lambda: west.encode("latin-1"), "a.lt": lambda: [text < other for _ in range(20)],
}.items():
    if name in sys.argv[1:] or not sys.argv[1:]: T(name, f)
