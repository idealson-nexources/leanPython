"""What one turn of a statement costs: instructions, objects made, and who makes them.

  objects.py [-f] BIN 'SETUP||STATEMENT'…      example: objects.py .lake/build/bin/leanPython 'def f(a): return a||f(i)' 'd = {}||d[i] = 1'

-f: the functions of the interpreter too, by their own instructions. SITE=DIR: a directory of packages that the statement imports (PYTHONPATH).

The statement runs in a `for i in range(…)` inside a function. Two runs under valgrind, of 10 and of 2,010 turns: their difference leaves the start out.
A call and a value of a generator are the first things to look at: a call made 5 objects on 23 December 2026.
"""
import collections, os, re, subprocess, sys, tempfile
from count import ENV, TMP, binary

if "SITE" in os.environ: ENV["PYTHONPATH"] = os.path.abspath(os.environ["SITE"])

TURNS = 2000
ALLOC = {"lean_alloc_small_object_core", "mi_malloc", "lean_alloc_small_object", "lean_alloc_object", "mi_malloc_small"}


def profile(b, code):
    """allocations by the function that asks for them, and own instructions by function"""
    with tempfile.NamedTemporaryFile(dir=TMP) as f:
        p = subprocess.run([binary("valgrind"), "--tool=callgrind", f"--callgrind-out-file={f.name}", b, "-S", "-c", code], stderr=subprocess.PIPE, text=True, env=ENV)
        if p.returncode: sys.exit(p.stderr[-1500:])
        lines = open(f.name).read().splitlines()
    known, made, own, after_call = {}, collections.Counter(), collections.Counter(), False

    def name(s):
        m = re.match(r"\((\d+)\)(?: (.*))?$", s)
        if m[2]: known[m[1]] = m[2]
        return re.sub(r"'\d+$", "", known[m[1]])  # 'N: depth of a recursion

    for l in lines:
        if l.startswith("fn="): here = name(l[3:])
        elif l.startswith("cfn="): to = name(l[4:])
        elif l.startswith("calls="):
            after_call = True
            if to in ALLOC and here not in ALLOC: made[here] += int(l[6:].split()[0])
        elif l and l[0] in "+-*0123456789":
            if after_call: after_call = False  # the cost of the call, counted in the callee
            else: own[here] += int(l.split()[1])
    return made, own


def main():
    args = sys.argv[1:]; functions = args[:1] == ["-f"]; args = args[functions:]
    if len(args) < 2 or not all("||" in x for x in args[1:]): sys.exit(__doc__)
    b = binary(args[0]); short = lambda x: x.replace("lp_LeanPython_", "").replace("LeanPython_VM_", "")[:110]
    for case in args[1:]:
        setup, stmt = case.split("||", 1)
        code = lambda n: f"{setup}\ndef go(_turns):\n  for i in range(_turns):\n    {stmt}\ngo({n})"
        profile(b, code(0))  # the first run of an interpreter may compile the library, and keep it
        (m0, o0), (m1, o1) = profile(b, code(10)), profile(b, code(10 + TURNS))
        made = {x: (m1[x] - m0[x]) / TURNS for x in m1}
        some = lambda r: sum(o1[x] - o0[x] for x in o1 if re.match(r, x)) / TURNS
        print(f"{stmt[:40]:40} {(sum(o1.values()) - sum(o0.values())) / TURNS:6.0f} instructions, {sum(made.values()):4.1f} objects;"
              f" making and freeing {some('mi_|lean_alloc|lean_free|lean::lean_del|lean_del'):4.0f}, counting references {some('lean_dec|lean_inc'):4.0f}")
        for x, v in sorted(made.items(), key=lambda t: -t[1]):
            if v >= .5: print(f"    {v:4.1f} {short(x)}")
        if functions:
            for x, v in sorted(((x, (o1[x] - o0[x]) / TURNS) for x in o1), key=lambda t: -t[1])[:25]: print(f"  {v:6.0f} {short(x)}")


if __name__ == "__main__": main()
