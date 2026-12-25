# A function that ends, after collections that knew its variables: what only they led to is garbage, what went elsewhere is not.
import gc, sys, weakref
class N: pass
ended = []
refs = []
def node(name, **more):
    n = N(); n.me = n; n.name = name; n.__dict__.update(more)
    refs.append(weakref.ref(n, lambda r: ended.append(name)))
    return n
def collect(what):
    ended.clear(); gc.collect()
    print(what, sorted(ended))

def ends(back):
    many = [[i] for i in range(6000)]
    x, y = node("x"), node("y", rows=many)
    gc.collect(); collect("in the function")
    return y if back else None
ends(False); collect("ended")
y = ends(True); collect("what it gave stays"); collect("and later")
print(y.name, len(y.rows), y.rows[5999]); del y; collect("not needed any more")

def callee(part, depth):
    mine = node("of the callee", part=part)
    if depth: callee(part, depth - 1)
    else: gc.collect(); collect("deep")
def caller():
    whole = node("whole", parts=[node(f"part {i}", rows=[[j] for j in range(2000)]) for i in range(4)])
    callee(whole.parts[1], 3); collect("back in the caller")
    print(len(whole.parts[1].rows), whole.parts[1].rows[1999])
    del whole.parts[1]; collect("a part taken out")
    p = whole.parts.pop(); del whole; collect("only one left")
    print(p.name, len(p.rows))
caller(); collect("the caller ended")

def fails():
    many = [[i] for i in range(6000)]
    x = node("of a function that failed")
    gc.collect(); collect("before it fails")
    raise ValueError(len(many))
try: fails()
except ValueError as e: err = e
collect("the traceback has the frame"); tb = err.__traceback__.tb_next
print(sorted(tb.tb_frame.f_locals), tb.tb_frame.f_locals["x"].name)
del tb, err; collect("without the traceback")

def frame():
    many = [[i] for i in range(6000)]
    x = node("of a frame that is kept")
    gc.collect(); collect("running")
    return sys._getframe()
f = frame(); collect("ended, and kept"); print(len(f.f_locals["many"]))
f.clear(); collect("cleared"); print(f.f_locals); del f

def inner():
    x = node("held by a function made here")
    many = [[i] for i in range(6000)]
    def f(): return x
    f.back = f
    gc.collect(); collect("made")
    return f
g = inner(); collect("held"); print(g().name); del g; collect("let go")
