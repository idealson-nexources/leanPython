"""What `__reduce__` of the iterators of built-in types gives, before the first item and after the last"""
from collections import OrderedDict as O, deque
import array, itertools, re, warnings
class G:
    def __getitem__(self, i): return "ab"[i]
    def __len__(self): return 2
for name, i in {"list": iter([1]), "rlist": reversed([1]), "tuple": iter((1,)), "rtuple": reversed((1,)), "str": iter("a"), "ustr": iter("é"), "bytes": iter(b"a"), "bytearray": iter(bytearray(b"a")), "range": iter(range(1)), "bigrange": iter(range(2**70, 2**70 + 1)),
          "dict": iter({1: 2}), "values": iter({1: 2}.values()), "items": iter({1: 2}.items()), "rdict": reversed({1: 2}), "ritems": reversed({1: 2}.items()), "set": iter({1}), "fset": iter(frozenset({1})), "odict": iter(O(a=1)), "rodict": reversed(O(a=1)),
          "deque": iter(deque([1])), "rdeque": reversed(deque([1])), "array": iter(array.array("b", b"a")), "seq": iter(G()), "rseq": reversed(G()), "view": iter(memoryview(b"a")), "enum": enumerate([1]), "zip": zip([1]), "map": map(abs, [1]), "filter": filter(None, [1]),
          "count": itertools.repeat(1, 1), "chain": itertools.chain([1]), "rrange": reversed(range(1)), "call": iter(lambda s=[1, 0]: s.pop(), 1)}.items():
    for k in range(2):
        with warnings.catch_warnings(action="ignore"):
            try: r = i.__reduce__()
            except Exception as e: r = type(e).__name__, str(e)
        print(name, k, re.sub("0x[0-9a-f]*", "0x", repr(r)))
        list(i)
