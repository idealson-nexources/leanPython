# The memory ends within one call of a built-in function (RLIMIT_AS): MemoryError, and never the end of the process. What needs a finite place is tried with
# more and more room: each try ends with MemoryError or with the right result.
import array
import collections
import io
import itertools
import marshal
import os
import re
import resource
import sys

MB = 1 << 20
KIND = resource.RLIMIT_AS
FREE = resource.getrlimit(KIND)


def limit(more):
    size = int(re.search(r"VmSize:\s+(\d+)", open("/proc/self/status").read())[1]) << 10
    resource.setrlimit(KIND, (size + int(more * MB), FREE[1]))


def ending(f, more):
    """0: a right result, 3: MemoryError, anything else is a fault: 6 for another exception, 5 for one while the first was handled."""
    pid = os.fork()
    if not pid:
        code = 5
        try:
            os.dup2(os.open("/dev/null", os.O_WRONLY), 2)
            limit(more)
            code = 0 if f() else 4
        except (MemoryError, SystemError):  # CPython's deque forgets to say which exception it is
            code = 3
        except BaseException as e:
            code = 6
            os.write(1, f"{e!r}\n".encode())
        finally:
            os._exit(code)
    return os.waitstatus_to_exitcode(os.waitpid(pid, 0)[1])


big = itertools.count(1 << 70)
texts = map("%0200d".__mod__, itertools.count())
endless = {
    "list": lambda: list(big),
    "tuple": lambda: tuple(zip(big, big)),
    "set": lambda: set(big),
    "frozenset": lambda: frozenset(texts),
    "dict": lambda: dict(zip(big, big)),
    "dict.fromkeys": lambda: dict.fromkeys(big),
    "extend": lambda: [].extend(texts),
    "deque": lambda: collections.deque(big),
    "Counter": lambda: collections.Counter(big),
    "sorted": lambda: sorted(big),
    "join": lambda: "".join(texts),
    "bytes": lambda: bytes(itertools.repeat(65)),
    "tee": lambda: (lambda pair: any(pair[0]))(itertools.tee(itertools.repeat(0))),
    "batched": lambda: list(map(list, itertools.batched(big, 3))),
    "set comprehension": lambda: {x for x in texts},
    "dict comprehension": lambda: {x: x for x in texts},
}
for name, f in endless.items():
    # what takes little for each item takes long to fill the room
    print(name, {ending(f, more) for more in ((10, 30) if name in ("bytes", "tee") else (10, 40))})


def dicts():
    x = []
    while True:
        x.append({1: x})


# the array of the list grows when next to nothing is left, for some of these margins
print("dicts in a list", {ending(dicts, quarter / 4) for quarter in range(20, 80)})

n = 400_000
mixed = [i * 7919 % 400_009 for i in range(n)]
floats = [float(x) for x in mixed]
text = "ab " * (8 * MB)
data = text.encode()
def local(start, *more):
    s = start
    for x in more:
        s += x
    return s


class Own:
    s = None


def attribute(start, *more):
    o = Own()
    o.s = start
    for x in more:
        o.s += x
    return o.s


def item(start, *more):
    o = [start]
    for x in more:
        o[0] += x
    return o[0]


finite = {
    "+": lambda: len(text + "-" + text) == 2 * len(text) + 1,
    "+= a little": lambda: len(local(text, "-", "+")) == len(text) + 2,
    "+=": lambda: len(local("-", text, text)) == 2 * len(text) + 1,
    "+= of an attribute": lambda: len(attribute(text, "-", text)) == 2 * len(text) + 1,
    "+= of an item": lambda: len(item(text, "-", text)) == 2 * len(text) + 1,
    "+= of bytes": lambda: len(local(data, b"-", data)) == 2 * len(data) + 1,
    "+= of a list": lambda: len(local([], mixed, mixed)) == 2 * n,
    "+= of a tuple": lambda: len(local((), tuple(mixed), (1,), tuple(mixed))) == 2 * n + 1,
    "sort": lambda: (s := mixed[:], s.sort(), s[0] <= s[1] <= s[-1])[2],
    "sorted, two kinds": lambda: sorted(mixed + floats[::8])[0] == 0,
    "sorted, reverse": lambda: sorted(mixed, reverse=True)[-1] == 0,
    "sorted, key": lambda: sorted(mixed, key=str)[0] == 0,
    "set": lambda: len(set(mixed)) == n,
    "repr": lambda: len(repr(mixed)) > n,
    "repr of a text": lambda: len(repr(text[: 12 * MB])) == 12 * MB + 2,
    "repr of bytes": lambda: len(repr(data[: 12 * MB])) == 12 * MB + 3,
    "split": lambda: len(text[: 3 * MB].split()) == MB,
    "split at a text": lambda: len(text[: 3 * MB].split("b")) == MB + 1,
    "split of bytes": lambda: len(data[: 3 * MB].split()) == MB,
    "splitlines": lambda: len(text[: 3 * MB].replace(" ", "\n").splitlines()) == MB,
    "replace": lambda: len(text.replace("b", "xyz")) == 5 * 8 * MB,
    "replace in bytes": lambda: len(data.replace(b"b", b"xyz")) == 5 * 8 * MB,
    "upper": lambda: text.upper()[:3] == "AB ",
    "encode": lambda: len(text.encode()) == len(text),
    "hex": lambda: len(data.hex()) == 2 * len(data),
    "join of bytes": lambda: len(b"-".join([data] * 4)) == 4 * len(data) + 3,
    "bytearray.extend": lambda: (b := bytearray(data), b.extend(data), len(b))[2] == 2 * len(data),
    "%": lambda: len("%s-%s" % (text, text)) == 2 * len(text) + 1,
    "f-string": lambda: len(f"{text}-{text}") == 2 * len(text) + 1,
    "StringIO": lambda: (f := io.StringIO(), f.write(text), f.write(text), len(f.getvalue()))[3] == 2 * len(text),
    "array": lambda: len(array.array("q", mixed)) == n,
    "marshal": lambda: marshal.loads(marshal.dumps(mixed[: n // 4])) == mixed[: n // 4],
    "ljust": lambda: len(text.ljust(2 * len(text))) == 2 * len(text),
    "1 << n": lambda: (1 << (400 * MB)) > 0,
}
for name, f in finite.items():
    ends = [ending(f, more) for more in (10, 40, 100, 900)]
    print(name, set(ends) <= {0, 3}, ends[-1] == 0, *([ends] if "-v" in sys.argv else []))
