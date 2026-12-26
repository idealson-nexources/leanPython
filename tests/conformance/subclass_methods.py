# subclasses of built-in types with methods of their own: which functions in C ask them, and which read what the object holds
import array, bisect, collections, io, json, sys, xml.etree.ElementTree as ET
log = []
def say(f):
    log.clear()
    try: r = f()
    except Exception as e: r = f"{type(e).__name__} {e}"
    print(repr(r) if not isinstance(r, ET.Element) else r.attrib, type(r).__name__, log)
def spy(base, **more):
    d = {}
    def add(n, f):
        def g(self, *a):
            log.append(n); return f(self, *a)
        d[n] = g
    for n, f in more.items(): add(n, f)
    return type(base.__name__.capitalize()[0], (base,), d)
L = spy(list, __iter__=lambda s: iter([7, 8]), __len__=lambda s: 2, __getitem__=lambda s, i: [7, 8][i], __contains__=lambda s, x: True, __bool__=lambda s: True)
T = spy(tuple, __iter__=lambda s: iter([7, 8]), __len__=lambda s: 2, __getitem__=lambda s, i: [7, 8][i])
D = spy(dict, __iter__=lambda s: iter("pq"), __len__=lambda s: 2, __getitem__=lambda s, k: "v" + k, keys=lambda s: ["p", "q"], items=lambda s: [("p", 1), ("q", 2)], values=lambda s: [5, 6])
S = spy(str, __str__=lambda s: "zz", __len__=lambda s: 5, __iter__=lambda s: iter("zz"), __getitem__=lambda s, i: "z")
I = spy(int, __int__=lambda s: 77, __index__=lambda s: 78, __str__=lambda s: "seventy", __repr__=lambda s: "I!", __float__=lambda s: 7.5, __bool__=lambda s: False)
F = spy(float, __float__=lambda s: 7.5, __repr__=lambda s: "F!", __str__=lambda s: "Fs", __int__=lambda s: 76)
B = spy(bytes, __bytes__=lambda s: b"zz", __iter__=lambda s: iter([1]), __len__=lambda s: 9, __getitem__=lambda s, i: 65)
l, t, d, s, i, f, b = L([1]), T((1,)), D(a=1), S("a"), I(5), F(1.5), B(b"ab")
for x in l, t, L(), T(), d, D(), s, i, f:
    for g in (json.dumps, lambda x: json.dumps({"a": x}), lambda x: json.dumps([x], indent=1), lambda x: json.dumps(x, sort_keys=True), lambda x: json.dumps({x: 1})): say(lambda: g(x))
for x in l, t, d: say(lambda: array.array("i", x)); say(lambda: array.array("d", [1.0]).extend(x)); say(lambda: array.array("i").fromlist(x))
say(lambda: array.array("d", [f, i])); say(lambda: array.array("B", b)); say(lambda: array.array("u", s))
for x in f, i, s: say(lambda: complex(x)); say(lambda: float(x)); say(lambda: int(x)); say(lambda: complex(1, x)) ; say(lambda: round(x)); say(lambda: divmod(x, 2))
for x in b, bytearray(b"q"), s, i:
    for m in b"%s", b"%b", b"%a", b"%r": say(lambda: m % x)
    say(lambda: b"%d" % x); say(lambda: b"%c" % x); say(lambda: b"%5s|" % (x,)); say(lambda: b"".join([x])); say(lambda: bytes(x)); say(lambda: bytearray(x))
say(lambda: ET.Element("a", d)); say(lambda: ET.Element("a", d, k="1")); say(lambda: ET.SubElement(ET.Element("a"), "b", d)); say(lambda: ET.Element("a", d).items())
say(lambda: str.maketrans(d)); say(lambda: "abc".translate(d)); say(lambda: "ab".translate(l)); say(lambda: "ab".translate(s))
for x in s, S("%s"), S("a%%"): say(lambda: x % ()); say(lambda: x % {}); say(lambda: x % d); say(lambda: x % (1,)); say(lambda: x % l)
def own(x, *k):
    y = type(x)(x) if False else x
    for a, v in k: y[a] = v
    return list.__repr__(y)
for g in (lambda x: x[0:1], ): pass
def assign(x, sl, v): x[sl] = v; return list.__repr__(x)
z = L([1, 2]); say(lambda: assign(z, slice(0, 1), z)); z = L([1, 2]); say(lambda: assign(z, slice(0, 2, 1), z)); z = L([1, 2]); say(lambda: assign(z, slice(None, None, -1), z))
z = L([1, 2]); say(lambda: (z.extend(z), list.__repr__(z))); z = L([1, 2]); say(lambda: list.__repr__(z.__iadd__(z))); say(lambda: assign([1, 2], slice(0, 1), l)); say(lambda: [0] + l); say(lambda: l + [0]); say(lambda: l * 2); say(lambda: t + (0,)); say(lambda: (0,) + t)
for x in [7], [(1, 2, 3)], ["ab"], ["a"], 7, [[1]], [(1, 2), 5]:
    say(lambda: collections.OrderedDict(x)); say(lambda: dict(x)); say(lambda: collections.OrderedDict().update(x)); say(lambda: {}.update(x)); say(lambda: collections.defaultdict(int, x)); say(lambda: collections.Counter(x))
for h in bisect.bisect, bisect.bisect_left, bisect.insort, bisect.insort_left:
    for x in set(), {1: 2}, set, 5, None, S("ab"), l, t: say(lambda: h(x, 1))
    say(lambda: h([1, 2, 3], 2, key=5)); say(lambda: h([1, "a"], 2.5))
for x in I(905), I(-1), I(2 ** 40): say(lambda: open(x)); say(lambda: io.FileIO(x))
say(lambda: int.from_bytes(b, "big")); say(lambda: int.from_bytes(l, "big")); say(lambda: sum(l)); say(lambda: max(t)); say(lambda: sorted(l)); say(lambda: "-".join(S2("ab")) if False else "-".join([s, s])); say(lambda: "-".join(s))
say(lambda: list(d)); say(lambda: dict(d)); say(lambda: {**d}); say(lambda: collections.OrderedDict(d)); say(lambda: d | {"k": 1}); say(lambda: {"k": 1} | d); say(lambda: (lambda **k: k)(**d)); say(lambda: (lambda *a: a)(*l)); say(lambda: [*t]); say(lambda: set(l)); say(lambda: frozenset(t)); say(lambda: collections.deque(l)); say(lambda: "%s %s" % t); say(lambda: "{0}".format(*l)); say(lambda: "%(p)s" % d); say(lambda: "{p}".format(**d)); say(lambda: "{p}".format_map(d)); say(lambda: eval("p", {}, d)); say(lambda: type("X", (), d).__dict__.get("a"))
