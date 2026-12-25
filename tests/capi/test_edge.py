import edge

def t(f, *a):
    try:
        print(f.__name__, f(*a))
    except Exception as e:
        print(f.__name__, type(e).__name__, e)

class A: pass
class B(A): pass
class C(B, int): pass

t(edge.texts)
edge.number, edge.text, edge.made, edge.cls = 5, "text", A(), A
for n in "good", "misnamed", "unnamed", "small", "number", "text", "made", "cls", "absent":
    t(edge.capsules, "edge." + n)
for o in edge.small, edge.good, edge.unnamed, edge.made, 5, "", (), None:
    print(edge.is_capsule(o))
for o in edge.small, edge.made, 5, (), [], "a", {}:
    t(edge.item, o)
for c in A, B, C, type("D", (B,), {"__slots__": ()}):
    print(type(edge.new_of(c)).__name__)

# a frame that never runs, also for code whose specialized instructions somebody asks for: another form of it is then what runs
source = """def f(a, b=2, *c, d, **e):
    x = 1
    def inner(): return a, x
    return inner
def shown():
    import dis
    return len(list(dis.get_instructions(f, adaptive=True))) > 5
"""
for last in "", "print(shown())":
    names = {}
    exec(source.replace("adaptive=True", "") if not last else source + last, names)
    o = edge.frame(names["f"].__code__, names)
    print(o.f_lineno, o.f_code is names["f"].__code__, o.f_globals is names, o.f_back, o.f_trace, sorted(o.f_locals))
    o.clear()
