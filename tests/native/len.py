#!/usr/bin/env python3
"""`len` of a list in C (`docs/native-length.md`): the data of `KernelLenCode.lean` are those of the C of this build, and the C, compiled, does on each line of `len.out` what the evaluator of `KernelC.lean` does
(`LeanPythonTest/NativeLen.lean` compares the same file): the number, and the counts of the value, of the cell and of the array after it (`-`: it ended).

    python3 tests/native/len.py      # after `lake build`, with Lean on the PATH"""
import pathlib
import subprocess
import sys
import tempfile

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
TOOL = [sys.executable, ROOT / "tools/native_len.py"]


def run(*cmd, **more):
    return subprocess.run([str(c) for c in cmd], capture_output=True, text=True, cwd=ROOT, **more)


def main():
    check = run(*TOOL, "--check")
    print(check.stdout.strip() or check.stderr.strip())
    bad = check.returncode != 0
    include = pathlib.Path(run("lean", "--print-prefix", check=True).stdout.strip()) / "include"
    want = (HERE / "len.out").read_text().splitlines()
    with tempfile.TemporaryDirectory() as d:
        d = pathlib.Path(d)
        (d / "slice.c").write_text(run(*TOOL, "--slice", check=True).stdout)
        (d / "len.c").write_text((HERE / "len.c").read_text())
        for level in ("-O1", "-O3"):
            for own in (True, False):
                # the arrays of Lean must have the memory that they say
                lines = [l for l in want if own or int(l.split(":")[0].split()[4]) < 100]
                asked = "".join(f"{l.split(':')[0]} {' '.join(str(int(f'{w} - ' not in l + ' ')) for w in 'xra')}\n" for l in lines)
                ours = ["-DOWN", "-Dlean_dec_ref_cold=own_cold", "-Dlean_big_size_t_to_int=own_big"] * own
                run("leanc", level, "-w", "-DNDEBUG", *ours, "-c", d / "slice.c", "-o", d / "slice.o", check=True)
                run("cc", level, "-w", "-DNDEBUG", *ours[:1], "-I", include, "-c", d / "len.c", "-o", d / "len.o", check=True)
                run("leanc", d / "slice.o", d / "len.o", "-o", d / "len", "-Wl,--unresolved-symbols=ignore-all", check=True)
                done = run(d / "len", input=asked)
                got = done.stdout.splitlines()
                same = got == lines and not done.returncode
                bad |= not same
                print(f"{level}, {'ends written by us' if own else 'the runtime of Lean'}: {len(lines)} calls, {'the same' if same else 'DIFFERENT'}")
                if not same:
                    print(*[f"  {a}\n  {b}" for a, b in zip(lines, got) if a != b][:5], done.returncode, sep="\n")
    sys.exit(bad)


main()
