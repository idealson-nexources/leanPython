# Marks of what is being read, with several threads.
import itertools, threading, time
# two tees read in two threads, whose sources wait for each other: neither is entered twice
a_in, b_in, a_go, b_go = (threading.Event() for _ in range(4))
def src(name, inside, go):
    inside.set(); go.wait(5)
    yield name + '1'
    yield name + '2'
def read(t, out):
    try: out.append(next(t)); out.append(next(t))
    except Exception as e: out.append(repr(e))
A, A2 = itertools.tee(src('a', a_in, a_go)); B, B2 = itertools.tee(src('b', b_in, b_go)); ra, rb = [], []
ta = threading.Thread(target=read, args=(A, ra)); ta.start(); a_in.wait(5)
tb = threading.Thread(target=read, args=(B, rb)); tb.start(); b_in.wait(5)
a_go.set(); ta.join(); b_go.set(); tb.join()
print(ra, rb, list(A2), list(B2))
# the same tee entered by two threads: refused, and usable afterwards
x_in, x_go = threading.Event(), threading.Event()
C, C2 = itertools.tee(src('c', x_in, x_go)); rc = []
tc = threading.Thread(target=read, args=(C, rc)); tc.start(); x_in.wait(5)
try: next(C2)
except RuntimeError as e: print(e)
x_go.set(); tc.join(); print(rc, list(C2))
# a source that raises, entered by its own thread, then read again
def bad():
    yield 'd1'
    try: next(D2)
    except RuntimeError as e: print(e)
    yield 'd2'
D, D2 = itertools.tee(bad()); print(next(D), next(D2), next(D), list(D2))
class Src:
    n = 0
    def __iter__(self): return self
    def __next__(self):
        self.n += 1
        if self.n == 2: raise KeyError(self.n)
        if self.n > 4: raise StopIteration
        return self.n
E, E2 = itertools.tee(Src()); print(next(E))
try: next(E)
except KeyError as e: print(repr(e))
print(next(E), list(E2), list(E), next(E2, 'end'))
