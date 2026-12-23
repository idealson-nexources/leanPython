# What a suspended generator lets go of is found by the collector, also when the generator is a global that it has seen many times.
import gc
F=[[] for _ in range(30000)]
class It:
    def __init__(s,n): s.n=n; s.me=s
    def __iter__(s): return s
    def __next__(s): return 1
    def __del__(s): print('del',s.n)
def h():
    for i in It('loop'):
        yield i
        break
    yield 5
    yield from It('delegate')
def th():
    try: yield from It('delegate')
    except ValueError: pass
    yield 7
H=h(); next(H); gc.collect(); gc.collect(); print(next(H)); print('loop left'); gc.collect(); print('.')
T=th(); next(T); F.append([[] for _ in range(90000)]); gc.collect(); gc.collect(); print(T.throw(ValueError)); print('delegate left'); gc.collect(); print('.')
