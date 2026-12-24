"""Where the processor time of a program goes, by kind of work of the interpreter, or by function of its machine code.

  samples.py run NAME PROGRAM ARG…       runs `PROGRAM ARG…` (the interpreter, and what it runs) and keeps the samples under NAME; then the table by kind
  samples.py kinds NAME [PHASE…]         the table again; one column for each phase, if the program tells its phases (tests/odoo/drive.py does)
  samples.py inside NAME KIND [-p PHASE] [-n LINES]      what the samples of one kind do, from the top of the stack
  samples.py functions NAME [-p PHASE] [-n LINES]        functions: on top of the stack (left), anywhere in it (right)
  samples.py callers NAME REGEX [-p PHASE] [-n LINES]    who calls the functions whose name matches

It takes one sample for 5 ms of processor time: some thousands are needed, so give it a program of 20 s or more. Shares can be compared from one run to
another, also on a loaded machine; times cannot. Needs gcc and binutils. The names of `KINDS` are those of the functions of `LeanPython/VM`: when "the rest"
grows, look at it with `functions` and complete the table.
"""
import argparse, bisect, collections, mmap, os, pickle, re, subprocess, sys
from count import DIR, ENV, HERE

OUT = DIR / "samples"
# functions of the evaluation: a sample belongs to what they asked for last
EVAL = {"execB", "evalB", "bodyValue", "execFrom", "execRare", "evalRare", "evalCond", "runBody", "genRun", "forLoop", "execTry"}
# the first that matches wins; names from the top of the stack to the first function of EVAL
KINDS = [(k, re.compile(r)) for k, r in [
    ("start of the interpreter", r"^initialize_LeanPython"),
    ("weak references", r"^(mkWeak|weakList|weakOf|guardKey|elemRefs)"),
    ("ssl, hashes of OpenSSL", r"libcrypto|libssl"),
    ("extension modules and the C API", r"Capi_(?!State_0__Capi_initFn)|PyLean|cpython-312|abi3|Ffi_c|libpq|libxml|libxslt|libffi"),
    ("garbage collector", r"^Gc_|^collect\b"),
    ("regular expressions", r"Sre"),
    ("compiling: parser, tree, code", r"Compile|Syn_|Symtab|Tree_|compileB|^compile"),
    ("bytecode made for dis", r"Bytecode_(?!TestApi|initFn)|CodeType"),
    ("json", r"Json"),
    ("pickle, struct", r"Pickle|Struct"),
    ("attributes: search along the MRO", None),
    ("isinstance with an abstract class", r"initAbc|abcData|abcImpl|Abc"),
    ("generators", r"^(genGo|lightGo|genNext|genSend|genStart|mkGen|genClose|genEnd|resume|lightEnd|genResume|gen[A-Z])"),
    ("instances: __new__, __init__", r"^instantiate"),
    ("attributes: read", r"^(fetch|fetchLast|getattr|mkMember|clsAttr|objGetattr|bind|special|lookupMro)"),
    ("attributes: write", r"^(store|setattr|objSetattr)"),
    ("calls of functions", r"^(callKw|callV|callAny|callFunc|callNat|callOther|callArgs|evalArgs|bindArgs|evalKw|dropFrame|newFrame|frameOf)"),
    ("dicts, sets, lists, comparisons", r"^(Dict_|PSet_|dictStr|getitem|setitem|contains|compareOp|eqv|hashV|hash|binop|next|iter|Containers|getIter|toList|sort)"),
    ("text", r"Strings|Text|Fast|^(fmt|format|strOf|strV|repr|lean_string)"),
    ("variables: read, write", r"^(assign|augment|lookupGlobal|lookupName|setLoc)"),
    ("objects: made, freed, counted", r"^(lean_alloc|lean_dec|lean_inc|lean::lean_del|lean_mk_|lean_copy|lean_array|mi_|_mi_|Value_0__Cell)"),
] for r in [r or r"^(mroStr|ownStr|methStr|inMro|mroStrAfter|superAttr)$|attrOp|attrPrim"]]
MRO = "attributes: search along the MRO"


def run(name, cmd):
    OUT.mkdir(parents=True, exist_ok=True); lib, src = OUT / "sampler.so", HERE / "sampler.c"
    if not lib.exists() or lib.stat().st_mtime < src.stat().st_mtime: subprocess.run(["gcc", "-O2", "-shared", "-fPIC", "-o", lib, src], check=True)
    f, phase = OUT / f"{name}.samples", OUT / f"{name}.phase"
    phase.write_bytes(bytes(4096)); f.unlink(missing_ok=True); (OUT / f"{name}.names").unlink(missing_ok=True)
    env = {"SAMPLES": str(f), "SAMPLE_PHASE": str(phase)}
    # the program is loaded with the sampler, the processes that it starts too, but they do not take samples: only `owner` does
    r = subprocess.run(["env", f"LD_PRELOAD={lib}", *cmd], env=os.environ | {"PYTHONHASHSEED": "0"} | env)
    if not f.exists(): sys.exit(f"no samples; the program ended with {r.returncode}")
    return r.returncode


def names(name):
    """[(phase, [names, from the top of the stack])]"""
    kept = OUT / f"{name}.names"
    if kept.exists(): return pickle.loads(kept.read_bytes())
    maps, rows = [], []
    for l in open(OUT / f"{name}.samples"):
        w = l.split()
        if w[0] == "M": a, b = (int(x, 16) for x in w[1].split("-")); maps.append((a, b, int(w[3], 16), w[6]))
        else: rows.append((int(w[0]), [int(x, 16) - (i > 0) for i, x in enumerate(w[1:])]))
    maps.sort(); files, memo = {}, {}

    def load(path):
        """symbols by address, and the segments of code: (offset in the file, address, size)"""
        s = set()
        for d in ([], ["-D"]):
            for l in subprocess.run(["nm", "-C", *d, path], capture_output=True, text=True).stdout.splitlines():
                w = l.split(None, 2)
                if len(w) == 3 and w[1] in "tTwWiu": s.add((int(w[0], 16), w[2]))
        segs = [l.split() for l in subprocess.run(["readelf", "-lW", path], capture_output=True, text=True).stdout.splitlines()]
        return sorted(s), [(int(w[1], 16), int(w[2], 16), int(w[4], 16)) for w in segs if w and w[0] == "LOAD" and "E" in "".join(w[6:-1])]

    def one(x):
        if x in memo: return memo[x]
        i = bisect.bisect(maps, (x, 1 << 63)) - 1; r = "?"
        if i >= 0 and x < maps[i][1]:
            a, _, offset, path = maps[i]
            if path not in files: files[path] = load(path)
            syms, segs = files[path]; at = x - a + offset; at = next((at - o + v for o, v, n in segs if o <= at < o + n), at)
            j = bisect.bisect(syms, (at, "\uffff")) - 1; r = syms[j][1] if j >= 0 else "?"
            for p in ("lp_LeanPython_LeanPython_VM_", "lp_LeanPython___private_", "LeanPython_VM_"): r = r.replace(p, "")
            r = r[:90] + (f" [{os.path.basename(path)[:24]}]" if ".so" in path else "")
        memo[x] = r; return r

    res = [(p, [one(x) for x in s]) for p, s in rows]; kept.write_bytes(pickle.dumps(res)); return res


def inner_of(s):
    return s[:next((i for i, x in enumerate(s) if x in EVAL), len(s))]


def kind(s):
    inner = inner_of(s)
    if not inner: return "evaluation itself"
    for k, r in KINDS:
        if r.search(s[0]) if k == MRO else any(map(r.search, inner)): return k
    return "the rest"


def kinds(name, want):
    T = collections.defaultdict(collections.Counter)
    for p, s in names(name): T[p][kind(s)] += 1
    ph = [int(x) for x in want] or sorted(T); n = {p: sum(T[p].values()) or 1 for p in ph}
    print(f"{'% of the samples of each phase':40}" + "".join(f"{p:8}" for p in ph)); print(f"{'samples':40}" + "".join(f"{n[p]:8}" for p in ph))
    rows = [k for k, _ in KINDS] + ["evaluation itself", "the rest"]
    for k in sorted(rows, key=lambda k: -sum(T[p][k] / n[p] for p in ph)): print(f"{k:40}" + "".join(f"{100 * T[p][k] / n[p]:8.1f}" for p in ph))


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    if sys.argv[1:2] == ["run"] and len(sys.argv) > 3: run(sys.argv[2], sys.argv[3:]); return kinds(sys.argv[2], [])
    a.add_argument("what", choices=["run", "kinds", "inside", "functions", "callers"]); a.add_argument("name"); a.add_argument("rest", nargs="*"); a.add_argument("-p", type=int); a.add_argument("-n", type=int, default=40)
    o = a.parse_args()
    if o.what == "run": a.error("run NAME PROGRAM ARG…")
    if o.what == "kinds": return kinds(o.name, o.rest)
    T = [s for p, s in names(o.name) if o.p is None or p == o.p]; n = len(T) or 1; print(len(T), "samples")
    if o.what == "functions":
        top = collections.Counter(s[0] for s in T); any_ = collections.Counter(x for s in T for x in set(s))
        for (x, i), (y, j) in zip(top.most_common(o.n), any_.most_common(o.n)): print(f"{100 * i / n:5.1f} {x[:60]:60} | {100 * j / n:5.1f} {y[:70]}")
    elif o.what == "inside":
        C = collections.Counter(" < ".join(inner_of(s)[:5]) for s in T if kind(s) == o.rest[0]); print(sum(C.values()), o.rest[0])
        for k, v in C.most_common(o.n): print(f"{100 * v / n:5.1f} {k}")
    else:
        r = re.compile(o.rest[0])
        for depth in (1, 2, 3):
            C = collections.Counter(" < ".join(s[i:i + 1 + depth]) for s in T for i in [next((i for i, x in enumerate(s) if r.search(x)), None)] if i is not None)
            print(f"-- {depth}: {100 * sum(C.values()) / n:.1f} %")
            for k, v in C.most_common(o.n): print(f"{100 * v / n:5.1f} {k}")


if __name__ == "__main__": main()
