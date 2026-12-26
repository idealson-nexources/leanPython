import dis, os, signal, sys, threading, warnings
import rest

code = (lambda: 1).__code__
print(rest.optimize(code) is code)

# what each instruction does to the stack: 2**31-1 where there is none
for op in sorted(dis.opmap.values()):
    print(op, [rest.effect(op, arg) for arg in (0, 1, 2, 5)], [rest.effect(op, 1, jump) for jump in (-1, 0, 1)])
print(rest.effect(-1, 0), rest.effect(400, 0), rest.effect(6, 0))

with warnings.catch_warnings(record=True) as w:
    warnings.simplefilter("always")
    rest.warn(None, "first"); rest.warn(DeprecationWarning, "second")
    print([(x.category.__name__, str(x.message), os.path.basename(x.filename), x.lineno) for x in w])
with warnings.catch_warnings():
    warnings.simplefilter("error")
    try: rest.warn(UserWarning, "third")
    except UserWarning as e: print(repr(e))

for b in (b"", b"a", b"some text"):
    name, bits, seed, h = rest.hash_def(b)
    print(name, bits, seed, h == hash(b))

os.environ["REST_TEST"] = "here"
print(rest.env("REST_TEST"), rest.env("REST_NONE"))

r, w = os.pipe()
os.set_blocking(w, False)
signal.signal(signal.SIGUSR1, lambda *a: print("handled"))
print(rest.wakeup(w)); os.kill(os.getpid(), signal.SIGUSR1); print(os.read(r, 9) == bytes([signal.SIGUSR1]))
print(rest.wakeup(-7) == w, signal.set_wakeup_fd(-1))

for data in (b"", b"a\nb\r\nc\rd", b"\r\r\n\n", b"a long line\r\nx\r"):
    for n in (0, 1, 2, 5, 64): print(n, rest.fgets_all(data, n))

print(rest.arena())

for a in (("1+1", 258, 0), ("x = 1/2", 257, 0x20000), ("a b", 257, 0), ("x = 1", 257, 0x400)):
    try: c = rest.compile_flags(*a); print(type(c).__name__, getattr(c, "co_filename", None), getattr(c, "co_flags", None))
    except SyntaxError as e: print(repr(e), e.filename)

# statements read one by one, with their prompts
source = b"""x = 5
x + 1

# nothing
def f(a):
    if a:
        return [a,
          2]

    return 3

f(1); f(0)
1/0
a b
if x:
  print("yes")
else:
  print("no")

'''two
lines'''
(1 +
raise ValueError("last")
2)
"""
for how in range(3):
    for ps in ((), ("p1 ", "p2 ")):
        if ps: sys.ps1, sys.ps2 = ps
        sys.stdout.flush()
        print(rest.one(source, how), hasattr(sys, "ps1"), flush=True)
        for n in ("ps1", "ps2"): sys.__dict__.pop(n, None)
print(x, f(1))
for text in (b"", b"\n", b"x = 6", b"if 1:\n  x = 7", b"(", b"from __future__ import annotations\ndef g(a: int): pass\ng.__annotations__\n", b"'\xff'\n", "'é'\n".encode()):
    print(rest.one(text, 1), x, flush=True)
print(rest.one(source, 3), sys.ps1, sys.ps2, flush=True)
del sys.ps1, sys.ps2
class Bad:
    def __str__(self): raise ValueError("no text")
sys.ps1 = Bad()
print(rest.one(b"3\n", 1), flush=True)
del sys.ps1

class A: pass
plain, keywords, fail = (rest.wrapper(A, k) for k in range(3))
print(type(plain).__name__, plain, plain.__name__, plain.__qualname__, plain.__objclass__ is A, plain.__doc__, plain.__text_signature__, keywords.__doc__, fail.__doc__)
a = A()
print(plain(a)[1:], plain(a, 1, 2)[1:], plain(a)[0] is a, keywords(a, 1, x=2)[1:], keywords(a)[1:])
A.plain = plain
print(a.plain(3)[1:], type(a.plain).__name__, a.plain.__self__ is a)
for f in (lambda: plain(), lambda: plain(1), lambda: plain(a, x=1), lambda: fail(a), lambda: fail(a, 1), lambda: a.plain(k=1)):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)

# in this thread and in one that already runs
def seen(): pass
for trace in (1, 0):
    go, done, l = threading.Event(), threading.Event(), []
    def run():
        done.set(); go.wait(); seen(); seen()
    t = threading.Thread(target=run); t.start(); done.wait()
    rest.all_threads(trace, l)
    seen(); go.set(); t.join()
    rest.all_threads(trace, None)
    seen()
    print(l)
