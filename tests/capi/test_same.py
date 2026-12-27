# id() of a text is not compared with the address that C has: here it is that of the `String` of Lean (docs/identity.md).
import gc, same
P = chr(0x10F800); S = "\ud800"
for s in "abc" * 5, "été" * 5, "€" * 9, "a" + S + "b", "a" + P + "b", "\U0001f600x":
    s = "".join([s, "!"]); other = "".join(list(s)); t = (s, [s], {s: s})
    print(ascii(s[:3]), same.give(s) is s, id(same.give(s)) == id(s), same.address(s) == same.address(t[0]) == same.address(t[1][0]) == same.address(t[2][s]))
    print(same.pair(s, s), same.pair(s, other), same.pair(s, s + "z"), same.pair(s + "z", s), other is s, same.address(other) == same.address(s))
    print(same.again(s), same.again(other))
    i = id(s); same.keep(s); del t; gc.collect(); print(same.take() is s, id(same.take()) == i)
    u = s; s += "more"; print(same.take() is u, same.take() is s, len(same.take()), len(s))  # `+=` in place must not change what C holds
    s = None; u = None; gc.collect(); print(id(same.take()) == i, same.take() == other, same.pair(same.take(), other))
    match same.take():
        case str() as x: print(x is same.take(), id(x) == i)
for c in "a", "é", "\x00", "ÿ": print(ascii(c), same.single(ord(c))[0], same.single(ord(c))[1] is ("x" + c)[1], same.address(c) == same.address(("x" + c)[1]))
print(same.single(-1), same.single(-1)[1] is "x"[1:])
for c in 0x100, 0x20AC, 0xD800, 0x10F000: r = same.single(c); print(r[0], ascii(r[1]))
