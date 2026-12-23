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
