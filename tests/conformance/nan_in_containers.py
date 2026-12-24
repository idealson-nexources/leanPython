# A NaN is found in a container that holds it, not in one that holds another NaN; the same for a complex number with a NaN inside.
import math

for a, b in ((float("nan"), float("nan")), (complex(math.nan, 1), complex(math.nan, 1)), (complex(1, math.nan), complex(1, math.nan))):
    x = [a]
    print(a == a, a in x, x == [a], x.count(a), x.index(a), (a,) == (a,), len({a, a}), {a: 1}.get(a))
    print(a == b, b in x, x == [b], x.count(b), (a,) == (b,), len({a, b}), {a: 1}.get(b))
