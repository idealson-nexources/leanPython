# Frames made by C code, of functions as they are and of functions that something looks at: their code may have more slots than it was compiled with.
import sys
import newframe


def none(): pass
def some(a, b=1, *c, d, **e):
    f = lambda: (a, f)
    return [g for g in c]
def gen(x): yield x
def outer():
    v = 1

    def inner():

        return v, [v for _ in "a"]
    return inner
inner = outer()


# CPython crashes on `f_locals` of a frame that lacks the variables of enclosing functions
def show(when):
    for f in none, some, gen, inner:
        r = newframe.frame(f.__code__, globals(), {})
        print(when, f.__name__, r.f_back, r.f_code is f.__code__, r.f_globals is globals(), r.f_lineno - f.__code__.co_firstlineno,
              f is inner or dict(r.f_locals))
        r.clear()


show("plain")
sys.settrace(lambda *a: None); show("traced"); sys.settrace(None)
m = sys.monitoring; m.use_tool_id(3, "t"); m.set_events(3, m.events.LINE); show("monitored"); m.set_events(3, 0); m.free_tool_id(3)
sys.setprofile(lambda *a: None); show("profiled"); sys.setprofile(None)
class Key(str):
    __hash__ = str.__hash__
    def __eq__(self, other): return str.__eq__(self, other)
odd = {Key("x"): 1, "__builtins__": __builtins__}; r = newframe.frame(some.__code__, odd); print("odd names", r.f_back, r.f_globals is odd)
# where they are before they run; the code of a module begins before its first line
v = compile("def f():\n v = 1\n class Free: w = v\n class Plain: a = 1\n async def co(): pass\n return (yield)", "f", "exec")
codes = [v, compile("\n\nx = 1", "f", "exec"), compile("1", "f", "eval"), compile("1", "f", "single"), v.co_consts[0], *[c for c in v.co_consts[0].co_consts if hasattr(c, "co_name")]]
for c in codes: r = newframe.frame(c, globals(), {}); print(c.co_name, r.f_lineno, r.f_lasti)
# the same where every function runs its bytecode: an option that CPython does not know, and leaves alone
if "again" not in sys.argv:
    import subprocess
    r = subprocess.run([sys.executable, "-X", "adaptive", __file__, "again"], capture_output=True, text=True)
    print(r.returncode, r.stderr[:80], r.stdout, sep="\n")
