# A value shown by the prompt (sys.displayhook): what the statement released has ended before.
import sys
class A:
    x = 5
    def __del__(self): print("del")
    def m(self): return 6
for s in ("A().x", "A().m()", "[A()][0].x + 1", "len([A()])", "A().x; A().m()"): exec(compile(s, "f", "single"))
def show(v): print("show", v)
sys.displayhook = show
exec(compile("A().x", "f", "single"))
print(A().x)
def f(): return A().x
print("r", f())
