#!/usr/bin/env python3
"""Functions written in Lean on large inputs, each in a thread (small stack) and in a process of its own: which ones end the interpreter?

    deep.py CPYTHON LEANPYTHON [WORD ...]     only the lines of deep.txt that hold one of the words

A recursion that is no loop once compiled overflows the stack there. Lines of deep.txt: what is done ## what comes before it, `@` for a new line. Printed: the
operations that end otherwise than with CPython: by a signal, with another exception, or not in time."""
import concurrent.futures as cf, os, subprocess, sys

OPS = [l.rstrip("\n").split(" ## ") for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "deep.txt"))]


def one(python, op, before):
    code = "import os,sys,threading\nN=1000000\n" + before.replace("@", "\n") + f"\ne_=[]\ndef f_():\n  try: {op}\n  except BaseException as x_: e_.append(x_)\nt_=threading.Thread(target=f_); t_.start(); t_.join()\nif e_: print(type(e_[0]).__name__, str(e_[0])[:100])\nsys.stdout.flush(); os._exit(0)"
    try: p = subprocess.run([python, "-c", code], capture_output=True, text=True, errors="replace", timeout=200)
    except subprocess.TimeoutExpired: return "too slow"
    return f"status {p.returncode} {p.stderr.strip()[-100:]}" if p.returncode else p.stdout.strip() or "good"


ops = [o for o in OPS if len(sys.argv) < 4 or any(w in " ## ".join(o) for w in sys.argv[3:])]; bad = 0
with cf.ThreadPoolExecutor(2) as pool:
    for o, a, b in zip(ops, pool.map(lambda o: one(sys.argv[1], *o), ops), pool.map(lambda o: one(sys.argv[2], *o), ops)):
        if a != b: bad += 1; print(" ## ".join(o)[:230], f"    CPython: {a}", f"    ours:    {b}", sep="\n", flush=True)
print(f"{len(ops)} operations, {bad} end otherwise")
