import gc, weakref
import keyed

class C: pass

kinds = {
    'instance': C,
    'class': lambda: type('T', (), {}),
    'function': lambda: (lambda: 0),
}
ways = 'alone in_dict found walked itself listed deleted with_list'.split()
for name, make in kinds.items():
    for way, title in enumerate(ways):
        refs = []
        for i in range(100):
            o = make()
            keyed.hold(o, way)
            refs.append(weakref.ref(o))
            del o
        gc.collect()
        print(name, title, sum(r() is not None for r in refs))
