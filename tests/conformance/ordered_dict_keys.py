"""OrderedDict: keys whose hash changed, methods that a subclass redefines"""
import re
from collections import OrderedDict
def attempt(name, f, *a):
    try: r = f(*a)
    except Exception as e: r = type(e).__name__, str(e)[:60]
    print(name, re.sub("0x[0-9a-f]*", "0x", str(r))[:100])
class Key:
    def __hash__(self): return self.h
od, ks = OrderedDict(), []
for i in range(11):
    k = Key(); k.h = i; od[k] = i; ks.append(k)
for k in ks: k.h += 1000
for name, f in {"repr": repr, "copy": lambda o: o.copy(), "items": lambda o: list(o.items()), "values": lambda o: list(o.values()), "keys": list, "popitem": lambda o: o.popitem()[1],
                "popitem first": lambda o: o.popitem(last=False)[1], "pop": lambda o: o.pop(ks[3]), "move": lambda o: o.move_to_end(ks[4]), "==": lambda o: o == o.copy(), "reversed": lambda o: list(reversed(o)),
                "reversed items": lambda o: list(reversed(o.items())), "del": lambda o: o.__delitem__(ks[5]), "dict": dict, "**": lambda o: {**o}, "clear": lambda o: o.clear()}.items(): attempt(name, f, od)
class Sub(OrderedDict):
    def keys(self): print("keys"); return super().keys()
    def __getitem__(self, k): print("getitem", k); return super().__getitem__(k)
    def items(self): print("items"); return super().items()
s = Sub(a=1, b=2)
for f in repr, dict, lambda o: {**o}, lambda o: o.copy(), lambda o: o == {"a": 1, "b": 2}, OrderedDict, lambda o: o | {}, lambda o: {} | o, dict.copy: attempt("sub", f, s)
