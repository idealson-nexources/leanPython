"""Build an interpreter that stops as soon as references are counted in a block that was given back.

    python3 tests/freed.py OUT [libpython]     after `lake build` (or `tools/libpython.py`): makes OUT, the program (or the library)

To count references in a freed block changes the list of free blocks. This shows much later, somewhere else, and not in every run: a count that goes up and
down again repairs itself, except for the addresses that Lean takes for a count that has run over (one place of the heap in sixteen). Here each function
that counts looks at the block first: a living object has a tag or fields in the upper half of its header, a free block the address of the next one. The C files
that Lean made are compiled again with a changed `lean.h` (some minutes; `JOBS=n`), and linked with everything else as it is: what the runtime of Lean and
C code count is not looked at. The program ends with status 77 after "FREED", the function, the block and the stack, as offsets that `python3 tests/freed.py -s OUT < text` names.
"""
import bisect
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUILD = ROOT / ".lake" / "build"
CHECK = r'''
extern void lp_freed(void*, const char*);
static inline void lp_look(lean_object* o, const char* f) { size_t w = *(size_t*)o; if (__builtin_expect(!(w >> 48) && (w >> 32) > 256, 0)) lp_freed(o, f); }
'''
STOP = r'''
extern int dprintf(int, const char*, ...); extern void* dlsym(void*, const char*); extern char __ehdr_start[]; extern void _exit(int);
void lp_freed(void* o, const char* f) {
  int (*trace)(void**, int) = (int(*)(void**, int))dlsym(0, "backtrace"); void* at[60]; int n = trace ? trace(at, 60) : 0;
  dprintf(2, "FREED %s %p %zx:", f, o, *(size_t*)o);
  for (int i = 1; i < n; i++) if ((size_t)at[i] - (size_t)__ehdr_start < 0x10000000) dprintf(2, " %zx", (size_t)at[i] - (size_t)__ehdr_start);
  dprintf(2, "\n"); _exit(77); }
'''


def run(*args):
    done = subprocess.run([str(a) for a in args], text=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=ROOT)
    if done.returncode:
        sys.exit(done.stderr[-3000:] or f"{args[0]}: status {done.returncode}")
    return done.stdout


def names(path):
    symbols = sorted((int(a, 16), n) for a, _, n in (x.split() for x in run("nm", "--defined-only", path).splitlines() if len(x.split()) == 3))
    places = [a for a, _ in symbols]
    for line in sys.stdin:
        head, colon, stack = line.rstrip("\n").rpartition(":")
        if not head.startswith("FREED"):
            print(line, end="")
            continue
        print(head)
        for x in stack.split():
            name = symbols[max(bisect.bisect(places, int(x, 16)) - 1, 0)][1]
            print("   ", re.sub(r"lp_LeanPython_(_private_\w+?_0__)?(LeanPython_)?(VM_)?", "", name)[:150])


def main():
    if sys.argv[1] == "-s":
        return names(sys.argv[2])
    out = pathlib.Path(sys.argv[1]).absolute()
    link = BUILD / "bin" / (("libpython3.12.so.1.0" if "libpython" in sys.argv[2:] else "leanPython") + ".rsp")
    lean = run("lean", "--print-prefix").strip()
    text = link.read_text()
    objects = re.findall(r'^"(/.*\.o(?:\.export)?)"$', text, re.M)
    with tempfile.TemporaryDirectory(dir=os.environ.get("TMPDIR")) as tmp:
        head = pathlib.Path(tmp, "lean")
        head.mkdir()
        for f in pathlib.Path(lean, "include", "lean").iterdir():
            (head / f.name).symlink_to(f)
        h = pathlib.Path(lean, "include", "lean", "lean.h").read_text()
        counts = [" void lean_inc_ref_n(lean_object * o, size_t n) {", " void lean_dec_ref(lean_object * o) {"]
        first = min(h.rindex("\n", 0, h.index(c)) for c in counts)
        h = h[:first] + CHECK + h[first:]
        for c in counts:
            if h.count(c) != 1:
                sys.exit(f"lean.h has changed:{c}")
            h = h.replace(c, c + " lp_look(o, __func__);")
        (head / "lean.h").unlink()
        (head / "lean.h").write_text(h)
        flags = ["-c", "-I", tmp, "-I", f"{lean}/include", "-ffp-contract=off", "-fdata-sections", "-ffunction-sections", "-fPIC", "-fvisibility=hidden",
                 "--sysroot", lean, "-nostdinc", "-isystem", f"{lean}/include/clang", "-O1", "-DNDEBUG", "-DLEAN_EXPORTING", "-w"]

        def again(k):
            # the module of an object is known by the function that initializes it
            made = re.findall(r" T initialize_LeanPython_(\w+)", run("nm", "--defined-only", objects[k]))
            if len(made) != 1:
                return None
            name = made[0].replace("_", "/")
            source, kept = BUILD / "ir" / (name + ".c"), pathlib.Path(objects[k]).parent
            if kept.name == "artifacts":
                # Lake's cache of artifacts: the C file is there too, and one in `ir` may be older
                source = kept / json.loads((BUILD / "lib" / "lean" / (name + ".trace")).read_text())["outputs"]["c"]
            if not source.exists():
                sys.exit(f"no C file for {name}: {source}")
            new = f"{tmp}/{k}"
            pathlib.Path(new + ".c").write_text(source.read_text() + (STOP if made[0] == "LeanPython_VM_Value" else ""))
            run(f"{lean}/bin/clang", *flags, "-o", new + ".o", new + ".c")
            return new + ".o"

        with ThreadPoolExecutor(int(os.environ.get("JOBS", "3"))) as jobs:
            new = list(jobs.map(again, range(len(objects))))
        for old, o in zip(objects, new):
            if o:
                text = text.replace(f'"{old}"', f'"{o}"')
        print(f"{sum(map(bool, new))} files of {len(objects)} compiled again")
        pathlib.Path(tmp, "link").write_text(text)
        run(f"{lean}/bin/clang", "-o", out, f"@{tmp}/link")


main()
