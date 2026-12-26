#!/usr/bin/env python3
"""The tree and the compiled code of each Python file of some folders, with CPython and with LeanPython: which files differ?

    trees.py CPYTHON LEANPYTHON FOLDER ..."""
import collections, os, subprocess, sys

CODE = r"""
import ast, hashlib, sys, tokenize, types, warnings
warnings.simplefilter("ignore"); sys.setrecursionlimit(20000)
h = lambda x: hashlib.md5(x.encode("utf-8", "backslashreplace")).hexdigest()[:12]
def names(c): return [c.co_name, c.co_qualname, c.co_varnames, c.co_names, c.co_freevars, c.co_cellvars, c.co_flags, c.co_argcount, c.co_firstlineno, [names(k) if isinstance(k, types.CodeType) else repr(sorted(k, key=repr)) if isinstance(k, frozenset) else repr(k) for k in c.co_consts], c.co_code.hex(), list(c.co_positions())]
for f in sys.stdin.read().split("\n"):
    if not f: continue
    r = []
    try:
        s = open(f, "rb").read(); t = ast.parse(s); r += [h(ast.dump(t, include_attributes=True)), h(ast.unparse(t))]
    except (SyntaxError, ValueError) as e: r += [f"{type(e).__name__} {e.args}"[:300], ""]
    except RecursionError: r += ["RecursionError", ""]
    try: n = names(compile(s, "f", "exec")); r += [h(repr(n[:-2])), h(repr(n))]
    except (SyntaxError, ValueError) as e: r += [f"{type(e).__name__} {e.args}"[:300], ""]
    except RecursionError: r += ["RecursionError", ""]
    print(f, *r, sep="\t", flush=True)
"""
files, seen = [], set()
for d in sys.argv[3:]:
    for b, _, fs in os.walk(d):
        for f in fs:
            p = os.path.join(b, f)
            if f.endswith(".py") and not os.path.islink(p) and (k := hash(open(p, "rb").read())) not in seen: seen.add(k); files.append(p)
files.sort(); parts = [files[i::2] for i in range(2)]


def run(python):
    ps = [subprocess.Popen([python, "-c", CODE], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, errors="replace") for _ in parts]
    import threading; out = [None] * len(ps)
    def go(i): out[i] = ps[i].communicate("\n".join(parts[i]))[0]
    ts = [threading.Thread(target=go, args=(i,)) for i in range(len(ps))]; [t.start() for t in ts]; [t.join() for t in ts]
    if any(p.returncode for p in ps): print(python, "ended with", [p.returncode for p in ps])
    return {l.split("\t")[0]: l.split("\t")[1:] for o in out for l in o.split("\n") if l}


a, b = run(sys.argv[1]), run(sys.argv[2]); kinds = collections.defaultdict(list)
for f in files:
    x, y = a.get(f), b.get(f)
    if y is None: kinds["no result"].append((f, ""))
    elif x != y:
        i = next(i for i in range(4) if x[i] != y[i]); kinds[["tree", "ast.unparse", "names, constants and flags of the code", "bytecode or positions"][i]].append((f, f"{x[i]} | {y[i]}"))
print(len(files), "files,", sum(map(len, kinds.values())), "differ")
for k, v in kinds.items(): print(f"== {k}: {len(v)}"); [print("  ", *x) for x in v[:40]]
