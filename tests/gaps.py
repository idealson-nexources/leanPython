"""The programs of docs/next-language.md: run each with CPython and with LeanPython, and write both outputs in the page again.

Usage: python3 tests/gaps.py CPYTHON LEANPYTHON [TITLE ...]     only the entries whose title has one of these words

CPYTHON is 3.12.16 (tests/final/setup.sh python builds it). A new entry needs only its program, in a ```python block. The names of the entries
whose outputs are now the same are printed: they can go.
"""
import os
import re
import subprocess
import sys
import tempfile

PAGE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "docs", "next-language.md")
# not a part of what the program says: tracebacks without their last line, what Lean writes when it reads outside of an array
NOISE = re.compile(r"Traceback|  |/\S*\(\+0x|/\S*\(__libc|backtrace:|Error: index out")
BLOCK = re.compile(r"(```python\n(.*?)```\n)(?:\n```text\nCPython: .*?\nhere:    .*?\n```\n)?", re.S)


def run(exe, code):
    options = re.match(r"# options: (.*)\n", code)
    with tempfile.TemporaryDirectory() as d:
        with open(d + "/p.py", "w") as f:
            f.write(code)
        p = subprocess.run([exe, "-W", "ignore::SyntaxWarning", *(options[1].split() if options else []), "p.py"], cwd=d, timeout=300,
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    said = [x for x in p.stdout.splitlines() if not NOISE.match(x)]
    return " / ".join(said + [f"[status {p.returncode}]"] * (p.returncode not in (0, 1)))


def main(cpython, ours, *words):
    cpython, ours, title, page = os.path.abspath(cpython), os.path.abspath(ours), "", []
    for part in re.split(r"^(?=##)", open(PAGE).read(), flags=re.M):
        title = part.split("\n")[0]

        def again(m):
            a, b = run(cpython, m[2]), run(ours, m[2])
            print("the same now:" if a == b else "differs:", title)
            return f"{m[1]}\n```text\nCPython: {a}\nhere:    {b}\n```\n"
        page.append(BLOCK.sub(again, part) if not words or any(w in title for w in words) else part)
    with open(PAGE, "w") as f:
        f.write("".join(page))


if len(sys.argv) < 3:
    sys.exit(__doc__)
main(*sys.argv[1:])
