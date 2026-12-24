# The range told of an error in reading the attribute of a method call, and in the call.
import sys
import traceback


class X:
    def bad(self, *a, **k):
        1 / 0

    @property
    def broken(self):
        raise AttributeError("inside")

    def line(self, *a, **k):
        return sys._getframe(1).f_lineno


x = X()
SRC = """x.absent()
x.absent(1, 2)
x.absent(k=1)
x.absent(*[1])
x.absent
x.absent.other()
x.absent().other
x.absent()()
y = x.absent()
[x.absent() for _ in [1]]
x.bad(x.absent(), 2)
x.absent(x.other())
x.broken()
x.bad()
x.bad(k=1)
x.bad().absent
'a'.absent()
[].absent(1)
(5).absent()
None.absent()
X.absent()
sys.absent()
x . absent ( )
(x.absent)()
(x).absent()
x.\u00e9t\u00e9()
f'{x.absent()}'
with x.absent(): pass
for _ in x.absent(): pass
return_ = lambda: x.absent()
x.absent(lambda: 0)
del x.absent
x.absent += 1
(x\n .absent\n ())
(x\n .absent(1,\n 2))
(x\n .bad\n ())
(x\n .bad(k=1))
(x\n .bad(*[]))
(\nx.bad)()
(\nx.absent)()
(x\n.\u00e9t\u00e9())
(x\n .line()\n .absent())
(x\n .bad(1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1))
import sys; (sys\n .absent())
import sys; (sys\n .exc_info(1))
import sys; (sys\n .exc_info(k=1))"""


def programs():
    # a line that begins with a blank or a closing one goes on with the one before
    out = []
    for line in SRC.split("\n"):
        if out and (out[-1].count("(") > out[-1].count(")")):
            out[-1] += "\n" + line
        else:
            out.append(line)
    return out


for s in programs():
    try:
        exec(compile(s, "<s>", "exec"), {"x": x, "X": X, "sys": sys})
    except Exception as e:
        t = e.__traceback__.tb_next
        print(repr(s), type(e).__name__, t.tb_lineno, list(t.tb_frame.f_code.co_positions())[t.tb_lasti // 2])
    else:
        print(repr(s), "nothing")


def one():
    x.absent()


def two():
    return x.absent(1, k=2)


def three():
    return (x
            .absent(1,
                    2))


def four():
    return x.bad(1)


for f in (one, two, three, four):
    try:
        f()
    except Exception:
        print(traceback.format_exc().split("\n", 3)[3].replace(__file__, "FILE"))

print((x
       .line()), (x
                  .line(k=1)), (x
                                .line(
                                    k=1)), (x
                                            .line(*[])))


# lines told to a trace function
def traced(f):
    seen = []

    def tr(frame, event, arg):
        if frame.f_code is f.__code__ and event == "line":
            seen.append(frame.f_lineno - f.__code__.co_firstlineno)
        return tr
    sys.settrace(tr)
    try:
        f()
    finally:
        sys.settrace(None)
    return seen


def a():
    (x
     .line
     (1,
      2))


def b():
    (sys
     .getrecursionlimit
     ())


def c():
    (x
     .line(
         k=1))


print(traced(a), traced(b), traced(c))
