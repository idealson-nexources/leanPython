"""Merges of dicts whose keys change the dict that is read, or the one that is written, while they are compared"""
class K:
    def __init__(self, n, f=None): self.n, self.f = n, f
    def __hash__(self): return self.n % 4
    def __eq__(self, o):
        for x in self, o:
            if x.f: f, x.f = x.f, None; f()
        return self.n == o.n
    def __repr__(self): return f"K{self.n}"
def attempt(name, f):
    try: r = f()
    except Exception as e: r = (type(e).__name__, str(e))
    print(name, r)
for how in "update", "|=", "|", "{**}", "fromkeys", "copy", "ctor":
    for what in "del next", "del last", "add", "set next", "clear", "del self", "clear self", "many":
        a = {K(1): 1, K(2): 2, K(3): 3}; b = {}
        ks = [K(i) for i in range(1, 9)]
        for k in ks: b[k] = k.n * 10
        def act():
            if what == "del next": del b[ks[2]]
            if what == "del last": del b[ks[7]]
            if what == "add": b["new"] = 1
            if what == "set next": b[ks[2]] = "changed"
            if what == "clear": b.clear()
            if what == "del self": del a[list(a)[0]]
            if what == "clear self": a.clear()
            if what == "many":
                for k in ks[2:]: del b[k]
        ks[1].f = act
        def run():
            global a
            if how == "update": a.update(b); return a
            if how == "|=": a |= b; return a
            if how == "|": return a | b
            if how == "{**}": return {**a, **b}
            if how == "fromkeys": return dict.fromkeys(b, 0)
            if how == "copy": return b.copy()
            if how == "ctor": return dict(a, **{}) | b
        attempt(f"{how} {what}", run)
