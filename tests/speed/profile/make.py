"""The profile that clang reads to optimize the program for what it does: docs/next-speed.md, "The profile".

  make.py [OUT.profdata]    from a clone already built (`lake build`): instruments its C files, runs CPython's own tests for this use
                            (`test.libregrtest.pgo`, less test_embed) and large.py, writes the profile. About ten minutes on four processors,
                            which must have nothing else to do. OUT: tools/profile/linux-x86_64.profdata, which the next `lake build` reads.
  make.py --with FILE BIN   the program of the clone compiled with a profile, without Lake
  make.py --check           after `lake build`: do the functions find their counts? Compiles again (5 minutes, nothing is written) with the commands that Lake used, clang
                            naming each function without counts; fails where the `static` ones of a file lost theirs, which happens when the file has another name.
                            It fails too where a function changed since the profile: make it last, on the very commit of the version.

In the environment: WORK (.lake/profile), CPYTHON (checkout of CPython 3.12.16, as for test_cpython.sh), JOBS.
The clang of Lean reads profiles but lacks the library that writes them and `llvm-profdata`: both are fetched from conda-forge, in clang's version.
"""
import concurrent.futures as cf, hashlib, json, os, pathlib, re, shutil, subprocess, sys

REPO = pathlib.Path(__file__).resolve().parents[3]; HERE = pathlib.Path(__file__).resolve().parent
WORK = pathlib.Path(os.environ.get("WORK", REPO / ".lake/profile")).absolute(); IR = str(REPO / ".lake/build/ir") + "/"
CPYTHON = pathlib.Path(os.environ.get("CPYTHON", REPO / ".lake/cpython-3.12.16")).absolute(); JOBS = int(os.environ.get("JOBS", os.cpu_count()))
LEAN = subprocess.run(["lean", "--print-prefix"], cwd=REPO, capture_output=True, text=True, check=True).stdout.strip()
# As Lake calls clang (`.lake/build/ir/**/*.trace`): the plain program made here has the hash of Lake's.
CFLAGS = f"""-I {LEAN}/include -fstack-clash-protection -ffp-contract=off -fdata-sections -ffunction-sections -fPIC -fvisibility=hidden
  -Wno-unused-command-line-argument --sysroot {LEAN} -nostdinc -isystem {LEAN}/include/clang -O3 -DNDEBUG -DLEAN_EXPORTING -Wno-everything""".split()
USE = ["-mllvm", "-pgso=false", "-mllvm", "-static-func-full-module-prefix=false"]
# Slower with their counts than without, no better cure was found: compiled as if there were no profile.
LEFT = ["lp_LeanPython_LeanPython_VM_sortQuick", "lp_LeanPython___private_LeanPython_VM_Gc_0__LeanPython_VM_Gc_loosen_walk"]
# The program ends by `_exit`, which writes no profile.
FLUSH = """#include <sys/syscall.h>
#include <unistd.h>
int __llvm_profile_write_file(void);
__attribute__((visibility("default"), noreturn)) void _exit(int c) {
  static int done; if (!done) { done = 1; __llvm_profile_write_file(); }
  for (;;) syscall(SYS_exit_group, c); }
"""


def tools():
    """llvm-profdata and the library, of the version of Lean's clang"""
    v = re.search(r"clang version (\S+)", subprocess.run([LEAN + "/bin/clang", "--version"], capture_output=True, text=True).stdout)[1]; n = v.split(".")[0]
    d = WORK / f"tools-{v}"; url = "https://conda.anaconda.org/conda-forge/"
    if not (d / "done").exists():
        shutil.rmtree(d, ignore_errors=True); d.mkdir(parents=True)
        for arch, exact, latest in (("linux-64", [f"llvm-tools-{n}", f"libllvm{n}"], ["libxml2-16", "icu", "libzlib", "zstd", "libstdcxx", "libgcc", "liblzma", "libiconv"]), ("noarch", [f"compiler-rt{n}_linux-64"], [])):
            subprocess.run(["curl", "-sSfL", "-o", d / "index.zst", f"{url}{arch}/repodata.json.zst"], check=True)
            index = json.loads(subprocess.run(["zstd", "-dc", d / "index.zst"], capture_output=True, check=True).stdout)["packages.conda"]
            for name in exact + latest:
                f = max((p["timestamp"], f) for f, p in index.items() if p["name"] == name and (name in latest or p["version"] == v))[1]
                subprocess.run(["curl", "-sSfL", "-o", d / f, url + arch + "/" + f], check=True)
                if hashlib.sha256((d / f).read_bytes()).hexdigest() != index[f]["sha256"]: sys.exit(f"{f}: not the file of the index")
                subprocess.run(f"unzip -qo '{f}' 'pkg-*' && zstd -dc pkg-*.tar.zst | tar x && rm -f pkg-*.tar.zst '{f}'", shell=True, cwd=d, check=True)
        (d / "index.zst").unlink(); (d / "done").touch()
    return str(d / f"bin/llvm-profdata-{n}"), str(d / f"lib/clang/{n}/lib/linux/libclang_rt.profile-x86_64.a")


def build(out, cflags, lflags=()):
    """the program from the C files of the clone"""
    names = [l.strip().strip('"') for l in open(REPO / ".lake/build/bin/leanPython.rsp")]; objs = {}
    def one(o):
        c = IR + o.removeprefix(IR).split(".c.o")[0] + ".c"; objs[o] = str(out) + ".o/" + c.removeprefix(IR)[:-2] + ".o"
        pathlib.Path(objs[o]).parent.mkdir(parents=True, exist_ok=True); subprocess.run([LEAN + "/bin/clang", "-c", "-o", objs[o], c, *CFLAGS, *cflags], check=True)
    with cf.ThreadPoolExecutor(JOBS) as ex: list(ex.map(one, sorted((x for x in names if x.startswith(IR)), key=lambda o: -os.path.getsize(o))))
    rsp = str(out) + ".rsp"; pathlib.Path(rsp).write_text("\n".join(f'"{objs.get(x, x)}"' for x in names) + "\n")
    subprocess.run([LEAN + "/bin/clang", "-o", str(out), "@" + rsp, *lflags], check=True); shutil.rmtree(str(out) + ".o")


def make(out):
    profdata, library = tools(); gen, raw = WORK / "instrumented", WORK / "raw"
    (WORK / "flush.c").write_text(FLUSH); subprocess.run(["cc", "-O2", "-fPIC", "-c", "flush.c", "-o", "flush.o"], cwd=WORK, check=True)
    build(gen, ["-fprofile-generate"], [str(WORK / "flush.o"), "-Wl,--export-dynamic-symbol=_exit", "-u__llvm_profile_runtime", library])
    shutil.rmtree(raw, ignore_errors=True); raw.mkdir()
    env = os.environ | {"LLVM_PROFILE_FILE": f"{raw}/p-%4m.profraw", "LEANPYTHON_CACHE": str(WORK / "cache"), "EXE": str(gen), "OUT": str(WORK / "tests"), "CPYTHON": str(CPYTHON), "T": "200", "LIMIT": "20", "JOBS": str(JOBS)}
    # a test that takes too long is stopped, and has been counted: some fail here
    want = re.findall(r"'(test_\w+)'", (CPYTHON / "Lib/test/libregrtest/pgo.py").read_text())
    subprocess.run([REPO / "test_cpython.sh", *(t for t in want if t != "test_embed")], env=env, cwd=REPO)
    subprocess.run([gen, HERE / "large.py"], env=env, check=True)
    text = WORK / "profile.txt"; subprocess.run([profdata, "merge", "-text", *raw.glob("*.profraw"), "-o", text], check=True)
    # names of static functions hold the path of the clone: only the name of the file is kept
    head, body = text.read_text().split(":ir\n", 1); rec = [re.sub(r"\A/.*/([^/\n]+\.c;)", r"\1", r.strip("\n")) for r in body.split("\n\n") if r.strip()]
    kept = [r for r in rec if r.split("\n", 1)[0].split(";")[-1] not in LEFT]
    if len(rec) - len(kept) != len(LEFT): sys.exit("a function of LEFT has another name now")
    text.write_text(head + ":ir\n" + "\n\n".join(kept) + "\n"); subprocess.run([profdata, "merge", text, "-o", out], check=True)
    n = int(re.search(r"Total functions: (\d+)", subprocess.run([profdata, "show", out], capture_output=True, text=True, check=True).stdout)[1])
    if n != len(kept): sys.exit(f"{n} functions written of {len(kept)}")
    print(f"{out}: {n} functions, {os.path.getsize(out) / 1e6:.1f} MB")


def check():
    """The names of the profile are `File.c;function` for what is `static`, `function` for the rest."""
    def one(t):
        t = str(t); name = os.path.basename(t).split(".c.o")[0] + ".c"
        m = re.search(r"\.> (\S+/clang -c -o .*)", "\n".join(x["message"] for x in json.load(open(t))["log"]))
        if not m: return name, None
        c = m[1].split(); src = c[4]; c[3] = "/dev/null"
        if not any(x.startswith("-fprofile-use=") for x in c): sys.exit(f"{t}: compiled without a profile")
        r = subprocess.run([x for x in c if not x.startswith("-Wno-profile")] + ["-mllvm", "-pgo-warn-missing-function"], capture_output=True, text=True)
        if r.returncode: sys.exit(r.stderr)
        lost = set(re.findall(r"no profile data available for function (\S+)", r.stderr)); old = len(set(re.findall(r"function control flow change detected \(hash mismatch\) (\S+)", r.stderr)))
        # defined here and not inline: those are in the file at the beginning of a line
        static = set(re.findall(r"^static (?!inline|const)[^;=(]*?(\w+)\([^;]*\)\s*\{", open(src).read(), re.M))
        return name, (os.path.basename(src), len(static), len(static & lost), len(lost), old)
    # the files of theorems are compiled too, but are no part of the program: nothing counts their functions
    linked = (REPO / ".lake/build/bin/leanPython.rsp").read_text(); traces = sorted((REPO / ".lake/build/ir/LeanPython").rglob("*.c.o.export.trace"))
    inside = [t for t in traces if str(t).removesuffix(".trace") in linked]; print(f"{len(traces) - len(inside)} files left aside, which the program does not have")
    with cf.ThreadPoolExecutor(JOBS) as ex: got = list(ex.map(one, inside))
    unknown = [n for n, x in got if not x]; got = [(n, x) for n, x in got if x]
    bad = [(n, x) for n, x in got if n != x[0] or x[1] >= 5 and x[2] == x[1]]
    for n, x in bad: print(f"{n}: compiled as {x[0]}, {x[2]} of {x[1]} static functions without counts")
    print(f"{len(got)} files: {sum(x[2] for _, x in got)} of {sum(x[1] for _, x in got)} static functions without counts; {sum(x[3] for _, x in got)} functions in all; {sum(x[4] for _, x in got)} changed since the profile")
    if unknown: print(f"{len(unknown)} files not looked at: they come from Lake's cache, without their command")
    # clang throws the counts of these away: the profile was made before the last change of the code
    sys.exit(bool(bad) or not got or any(x[4] for _, x in got))


if __name__ == "__main__":
    WORK.mkdir(parents=True, exist_ok=True)
    if sys.argv[1:] == ["--check"]: check()
    elif len(sys.argv) == 4 and sys.argv[1] == "--with": build(pathlib.Path(sys.argv[3]).absolute(), ["-fprofile-use=" + os.path.abspath(sys.argv[2]), *USE])
    elif len(sys.argv) < 3 and not sys.argv[-1].startswith("-"): make(os.path.abspath(sys.argv[1]) if sys.argv[1:] else REPO / "tools/profile/linux-x86_64.profdata")
    else: sys.exit(__doc__)
