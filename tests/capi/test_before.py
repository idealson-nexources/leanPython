import gc, before
types = [before.get(i) for i in range(6)]
def show():
    for t in types: print(before.look(t), type(t).__name__, before.look(type(t())), before.look({1: t}[1]), t is before.get(before.look(t)[0]))
show()
gc.collect()
show()
class Sub(types[3]): pass
print(before.look(Sub), before.look(Sub.__base__), [before.look(t) for t in Sub.__mro__])
print(before.look(int), before.look(before.look))
print([before.look(t)[2] for t in types for _ in range(1000)] == [t for t in [7, 100, 101, 102, 103, 104] for _ in range(1000)])
