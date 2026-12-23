"""Methods of operators between built-in types: which ones leave the answer to the other operand."""
import array
import operator
import warnings

warnings.simplefilter("ignore")
values = [1, True, 1.0, 1j, b"a", bytearray(b"a"), {1}, frozenset([1]), {1: 1}.keys()]
for a in values:
    for b in values:
        out = []
        for name in "eq ne lt le gt ge".split():
            r = getattr(type(a), f"__{name}__")(a, b)
            out.append("N" if r is NotImplemented else str(r)[0])
        print(type(a).__name__, type(b).__name__, *out)

for x in (memoryview(b"ab"), array.array("b", [1])):
    for f in (lambda: 3 * x, lambda: x * 2, lambda: x + b"b", lambda: b"b" + x, lambda: bytearray(b"b") + x):
        try:
            print(f())
        except TypeError as e:
            print(e)

print(bytearray.__mod__(bytearray(b"%d"), 5), bytes.__rmod__(b"a", b"-%s"), bytes.__rmod__(b"a", 1))


class Wide(float):
    def __gt__(self, other):
        return "gt"

    def __eq__(self, other):
        return "eq"


w = Wide(2.0)
print(1 < w, 1 == w, True < w, operator.lt(1, w), 1.0 < w)
