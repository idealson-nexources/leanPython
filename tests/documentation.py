"""The examples of CPython's documentation, run by two interpreters: which print something else.

Usage: python3 tests/documentation.py CPYTHON LEANPYTHON DOC [page ...]

DOC: the directory `Doc` of CPython 3.12.16's sources; a page: library/json.rst. Each page is run in a directory of its own, its examples (`>>>` and
`testcode`) one after the other in one namespace. JOBS (2): pages at a time. Times, identities, numbers of processes and random names always differ.
"""
import concurrent.futures
import glob
import json
import os
import re
import subprocess
import sys
import tempfile

# these want a screen, a browser or somebody at the keyboard; the FAQ of decimal makes a number of a billion digits
SKIP = {"library/turtle.rst", "library/webbrowser.rst", "library/tkinter.rst", "library/tkinter.ttk.rst", "library/pdb.rst", "library/decimal.rst"}


def examples(text):
    """The kind, the line and the source of each example, in the order of the page."""
    import doctest
    import textwrap
    parser = doctest.DocTestParser()
    lines = text.split("\n")
    items = []
    plain = []
    first = i = 0

    def flush():
        page = "\n".join(plain)
        try:
            items.extend(("single", e.lineno + first, e.source) for e in parser.get_examples(page))
        except ValueError:
            # what follows is refused as a whole for one block: block by block
            for g in re.split(r"\n\s*\n(?=\s*>>>|\S)", page):
                try:
                    items.extend(("single", first, e.source) for e in parser.get_examples(g))
                except ValueError:
                    pass
        plain.clear()

    while i < len(lines):
        m = re.match(r"( *)\.\. (testcode|testsetup)::", lines[i])
        if not m:
            plain.append(lines[i])
            i += 1
            continue
        flush()
        start = i
        i += 1
        block = []
        while i < len(lines) and (not lines[i].strip() or len(lines[i]) - len(lines[i].lstrip()) > len(m[1])):
            block.append(lines[i])
            i += 1
        while block and (not block[0].strip() or re.match(r"\s*:\w+:", block[0])):
            block.pop(0)
        items.append(("exec", start, textwrap.dedent("\n".join(block)) + "\n"))
        first = i
    flush()
    return items


def run(page, out):
    """In each of the two interpreters."""
    import io
    import random
    import signal
    import traceback

    class Slow(BaseException):
        pass

    def late(*_):
        raise Slow

    with open(page, encoding="utf-8") as f:
        items = examples(f.read())
    space = {"__name__": "__main__", "__builtins__": __builtins__}
    done = []
    random.seed(1)
    signal.signal(signal.SIGALRM, late)
    sys.argv = [""]
    real = sys.stdout, sys.stderr
    for kind, line, source in items:
        sys.stdout = sys.stderr = said = io.StringIO()
        signal.alarm(10)
        try:
            try:
                exec(compile(source, f"<{line}>", kind, 0, True), space)
            except SyntaxError as e:
                said.write("".join(traceback.format_exception_only(e)))
            except (Exception, SystemExit, KeyboardInterrupt) as e:
                said.write("".join(traceback.format_exception(type(e), e, e.__traceback__.tb_next if e.__traceback__ else None)))
            except Slow:
                said.write("more than 10 s\n")
        finally:
            signal.alarm(0)
            sys.stdout, sys.stderr = real
        done.append((line, source, "closed" if said.closed else said.getvalue()))
        # after each example: the next may end the process
        with open(out, "w") as f:
            json.dump(done, f)
    os._exit(0)


def same(text):
    return re.sub(r"0x[0-9a-f]+|/tmp/tmp\w+", "#", re.sub(r'File "[^"]*/(?:Lib|python3\.12)/', 'File "', text))


def compare(programs, doc, page):
    said = []
    env = {k: v for k, v in os.environ.items() if not k.startswith("PYTHON")} | {"PYTHONHASHSEED": "0"}
    for exe in programs:
        with tempfile.TemporaryDirectory() as place, tempfile.TemporaryDirectory() as work:
            out = os.path.join(place, "out")
            try:
                subprocess.run([exe, "-W", "always", os.path.abspath(__file__), "--run", os.path.join(doc, page), out], cwd=work, env=env,
                               stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=300)
            except subprocess.TimeoutExpired:
                pass
            try:
                with open(out) as f:
                    said.append(json.load(f))
            except (OSError, ValueError):
                said.append([])
    a, b = said
    text = [f"== {page}: {len(a)} examples were run by the first, {len(b)} by the second"] if len(a) != len(b) else []
    for (line, source, x), (_, _, y) in zip(a, b):
        if same(x) != same(y):
            text.append(f"== {page}:{line}\n{source.rstrip()[:400]}\n-- CPython\n{x.rstrip()[:600]}\n-- here\n{y.rstrip()[:600]}")
    return len(a), text


def main():
    *programs, doc = map(os.path.abspath, sys.argv[1:4])
    pages = sys.argv[4:]
    if not pages:
        for d in "library", "tutorial", "howto", "reference", "whatsnew", "faq":
            for p in sorted(glob.glob(os.path.join(doc, d, "*.rst"))):
                with open(p, encoding="utf-8") as f:
                    text = f.read()
                if (">>>" in text or "testcode::" in text) and os.path.relpath(p, doc) not in SKIP:
                    pages.append(os.path.relpath(p, doc))
    count = differ = 0
    with concurrent.futures.ThreadPoolExecutor(int(os.environ.get("JOBS", 2))) as pool:
        for n, text in pool.map(lambda p: compare(programs, doc, p), pages):
            count += n
            differ += len(text)
            if text:
                print("\n".join(text), flush=True)
    print(count, "examples,", differ, "differ")


if __name__ == "__main__":
    if sys.argv[1:2] == ["--run"]:
        run(*sys.argv[2:4])
    elif len(sys.argv) < 4:
        sys.exit(__doc__)
    else:
        main()
