# `==` and `!=` of two texts: equal and not the same object, with surrogates, of a subclass, and beside other types (compareOp, LeanPython/VM/Ops.lean)
import operator


class Plain(str):
    pass


class Odd(str):
    def __eq__(self, other):
        print("eq", end=" ")
        return "odd"

    def __ne__(self, other):
        print("ne", end=" ")
        return NotImplemented

    __hash__ = str.__hash__


class Half(str):
    def __eq__(self, other):
        print("half", end=" ")
        return NotImplemented

    __hash__ = str.__hash__


def pieces(s):
    return "".join([c for c in s])


texts = ["", "a", "ab", "é", "\U0001f600", "\ud800", "a\ud800", "\ud83d\ude00", "\udfff", "\ue000", "\U000f0000", "\U0010ffff", "x" * 300, "x" * 299 + "y"]
for s in texts:
    print(ascii(s[:4]), [int(s == t) for t in texts], [int(s != t) for t in texts])
    other = pieces(s)
    print(s == other, s != other, not s == other, not s != other, (s == other) is True)
    if s == other and not s != other:
        print("same", end=" ")
    print([f(s, other) for f in (operator.eq, operator.ne, operator.le, operator.ge, operator.lt, operator.gt)])
for a in "ab", Plain("ab"), Odd("ab"), Half("ab"), Plain("\ud800"), "\ud800":
    for b in "ab", pieces("ab"), Plain("ab"), Odd("ab"), Half("ac"), "\ud800":
        print(a == b, a != b, "yes" if a == b else "no", "yes" if a != b else "no")
for x in b"ab", 1, None, ["ab"], ("a", "b"), 1.5:
    print("ab" == x, "ab" != x, x == "ab", x != "ab", "\ud800" == x, x != "\ud800")
for s, t in ("a", "b"), ("\ud800", "a"), ("a", "\ud800"):
    print(s < t, s <= t, s > t, s >= t)
    for x in 1, None, b"a":
        for f in operator.lt, operator.ge:
            try:
                print(f(s, x))
            except TypeError as e:
                print(e)
print("a" == "a" == "a", "a" == "a" != "a", "a" != "b" != "a", "ab" == pieces("ab") == Plain("ab"))
