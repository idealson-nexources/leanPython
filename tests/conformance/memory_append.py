# `s += t` for which the system has no room: `MemoryError`, and `s` holds what it held. Each function runs once: when it has run often, CPython 3.12 (`BINARY_OP_INPLACE_ADD_UNICODE`)
# clears the variable, and the program stops when it reads it.
import resource


def grow(s, t):
    old = len(s)
    try:
        s += t
    except MemoryError as e:
        return type(e).__name__, e.args, old, len(s), s[:2]
    return old, len(s), s[:2], s[-2:]


def grow_kept(s, t):
    kept = s
    try:
        s += t
    except MemoryError as e:
        return type(e).__name__, e.args, s is kept
    return s is kept


big = "a" * 200_000_000
old = resource.getrlimit(resource.RLIMIT_AS)
with open("/proc/self/statm") as f:
    size = int(f.read().split()[0]) * resource.getpagesize()
resource.setrlimit(resource.RLIMIT_AS, (size + 100_000_000, old[1]))
try:
    one, two = grow(big, big), grow_kept(big, big)
finally:
    resource.setrlimit(resource.RLIMIT_AS, old)
print(one)
print(two)
print(grow(big, "bc"))
