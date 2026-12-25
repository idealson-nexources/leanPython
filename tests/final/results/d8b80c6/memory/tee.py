# What tee keeps for the iterator that is behind: CPython 8 bytes an item, in blocks of 57
import itertools, sys
def rss(): return int(open("/proc/self/statm").read().split()[1]) * 4096
n = int(sys.argv[1]); r = rss()
a, b = itertools.tee(itertools.repeat(None, n)); any(a)
print("bytes per item", round((rss() - r) / n)); del b; print("done")
