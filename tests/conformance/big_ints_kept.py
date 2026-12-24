# The words of big integers lie in the heap that the collector and tracemalloc walk: some of them look like the header of an object. They must neither
# be followed nor changed.
import gc, sys, tracemalloc
from decimal import Decimal

def words(n):
    """integers of n words, the lowest one made like a header: tag of a cell, an array, bytes, a text, a constructor; marks; size; references"""
    return [(k + 1 << 64 * (n - 1)) | tag << 56 | marks << 48 | 16 << 32 | refs
            for k in range(40) for tag in (253, 249, 248, 246, 0) for marks in (0, 8, 16, 24, 88) for refs in (1, 2, 0x80000001)]

class Box: pass
kept = {n: words(n) for n in range(2, 6)}
texts = {n: list(map(hex, xs)) for n, xs in kept.items()}
decimals = [Decimal(x).scaleb(-5) for x in kept[2]]; written = list(map(str, decimals))
box = Box(); box.kept = kept; sys.modules["kept_here"] = box
for turn in range(3):
    gc.collect(); box.turn = turn; box.more = [[turn], kept[2]]; gc.collect()
    print([list(map(hex, xs)) == texts[n] for n, xs in kept.items()], list(map(str, decimals)) == written)
tracemalloc.start(); extra = words(2); gc.collect(); tracemalloc.stop()
print([list(map(hex, xs)) == texts[n] for n, xs in kept.items()], extra == kept[2])
for n in range(2, 6):
    # made, enlarged and dropped: what one gives back is the next one's
    total = 0
    for x in kept[n]: total += x * x >> 64; total ^= -x << 200
    print(n, total % 1000000007, total.bit_length())
