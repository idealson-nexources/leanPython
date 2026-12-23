import gc, os, sys, random, weakref
import interps as m

def say(*a):
    print(*a, flush=True)
def run(i, text):
    sys.stdout.flush()
    r = m.run(i, text + "\nimport sys; sys.stdout.flush(); sys.stderr.flush()")
    if r: say("status", r)

say("main", m.number(), m.add("a"), m.items())
base = m.start(0)
say(m.start(1) - base)
# a state for each
for i in (0, 1):
    run(i, "import interps as m, sys\nprint('there', m.number() != 0, m.items(), m.add([1, 2]), m.add({}), m.items())")
say(m.items(), m.add("b"))
# exceptions of each one's own class
run(0, "try: m.fail(3)\nexcept m.Error as e: print('caught', e.args, type(e).__name__)")
try: m.fail(4)
except m.Error as e: say("caught", e.args)
# modules, streams, builtins and hooks do not leak
sys.leak = 1
import builtins; builtins.leak = 2
run(0, "import builtins\nprint(hasattr(sys, 'leak'), hasattr(builtins, 'leak'), 'random' in sys.modules, __name__)\nbuiltins.other = 3; sys.argv = ['x']; sys.setrecursionlimit(500)")
say(hasattr(builtins, "other"), sys.argv != ["x"], sys.getrecursionlimit() != 500)
run(0, "print(builtins.other, sys.argv, sys.getrecursionlimit())")
# errors that nobody catches
sys.stderr.flush(); os.dup2(1, 2)
run(1, "def f(): raise KeyError('lost')\ntry: f()\nexcept KeyError as e: print(repr(e))")
say(m.run(1, "import sys; sys.stderr = sys.stdout\nraise ValueError('shown')"))
say(m.run(1, "x = ("))
# exchanges
l, t = m.turns(0, 300)
say(len(l), sum(l), t)
random.seed(5)
for i in (0, 1): run(i, "class N:\n    def __init__(s, n): s.n = n; s.me = s\n    def __del__(s): gone.append(s.n)\ngone = []; live = {}; import gc, weakref")
class N:
    def __init__(s, n): s.n = n; s.me = s
    def __del__(s): gone.append(s.n)
gone, live = [], {}
for k in range(200):
    w = random.randrange(3); n = random.randrange(20)
    if w == 2: live[n] = N(k)
    else: run(w, f"live[{n}] = N({k}); m.add({n})")
    if k % 50 == 49:
        gc.collect(); run(0, "r = gc.collect()")
gc.collect(); say(len(gone) + len(live), sorted(gone)[:5])
for i in (0, 1): run(i, "r = gc.collect(); print(len(gone) + len(live), len(m.items()))")
# weak references and finalizers
run(0, "a = N(-1); f = weakref.finalize(a, print, 'finalized'); w = weakref.ref(a); del a; r = gc.collect(); print(w(), gone[-1])")
x = N(-2); w = weakref.ref(x)
run(0, "r = gc.collect()")
say(w() is x)
del x; gc.collect(); say(w(), gone[-1])
# dicts for C code
say(m.keep([1]), m.keep([2]))
run(0, "print(m.keep('there'), m.keep('again'))")
say(m.keep(None))
# ends, last one first, with what is asked for at the end
run(0, "import atexit; atexit.register(print, 'end of the first', flush=True)")
run(1, "import atexit; atexit.register(print, 'end of the second', flush=True)\nimport threading\nt = threading.Thread(target=lambda: None); t.start(); t.join()")
m.stop(1); say("stopped")
m.stop(0); say("stopped")
gc.collect()
say(m.items(), m.add("c"), len(live))
# one after another
for i in range(5):
    m.start(2); run(2, "import interps as m, json\nm.add(1); x = json.dumps({'a': [1]})"); m.stop(2)
say("done", m.number())
# all are over
import _xxsubinterpreters as s
say(s.list_all())
