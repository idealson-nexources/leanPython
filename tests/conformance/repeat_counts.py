# How many times something is repeated must fit in an index.
import array
import collections

for v in array.array("q", [1]), array.array("q"), collections.deque([1]), collections.deque(), bytearray(b"a"), [1], (1,), "a", b"a":
    for n in 2**64, -(2**64), 2**63, True, 0, -3:
        for how in "v * n", "n * v", "v.__imul__(n)":
            if how[0] == "v" and how[1] == "." and not hasattr(v, "__imul__"):
                continue
            w = v[:] if not isinstance(v, collections.deque) else v.copy()
            try:
                print(type(v).__name__, len(v), n, how, eval(how, {"v": w, "n": n}))
            except (OverflowError, MemoryError) as e:
                print(type(v).__name__, len(v), n, how, type(e).__name__, e)
