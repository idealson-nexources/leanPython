# An iterator that two threads share, or that the code which gives its items uses too: its place is read again after that code has run.
# Nothing here is left to chance: the code that gives an item waits until the other thread has taken its own.
import threading


class Source:
    """Numbers from 0. The call for the item `stop` waits until another thread has taken some."""
    def __init__(self, n, stop):
        self.n, self.stop, self.next = n, stop, 0
        self.here, self.go = threading.Event(), threading.Event()

    def give(self, i):
        if i == self.stop and not self.here.is_set():
            self.here.set()
            self.go.wait(20)
        return i

    def __len__(self):
        return self.n

    def __getitem__(self, i):
        if i >= self.n:
            raise IndexError(i)
        return self.give(i)

    def __iter__(self):
        return self

    def __next__(self):
        i = self.next
        if i >= self.n:
            raise StopIteration
        self.next += 1
        return self.give(i)


class Sequence:
    """The items of a source, through `__getitem__` alone."""
    def __init__(self, source):
        self.source = source

    def __len__(self):
        return self.source.n

    def __getitem__(self, i):
        return self.source[i]


def shared(name, make, stop, take):
    s = Source(8, stop)
    it = make(s)
    mine, other = [], []
    t = threading.Thread(target=lambda: mine.extend(it))
    t.start()
    s.here.wait(20)
    for _ in range(take):
        other.append(next(it, "end"))
    s.go.set()
    t.join()
    print(name, mine, other, next(it, "end"))


for take in 1, 3, 9:
    shared("enumerate", enumerate, 2, take)
    shared("enumerate from", lambda s: enumerate(s, 2**70), 2, take)
    shared("__getitem__", lambda s: iter(Sequence(s)), 2, take)
    shared("reversed", lambda s: reversed(Sequence(s)), 5, take)
    shared("call", lambda s: iter(s.__next__, 100), 2, take)


# the same from the code itself, without threads
class Nested:
    def __init__(self, n, at):
        self.n, self.at = n, at

    def __len__(self):
        return self.n

    def __getitem__(self, i):
        if i >= self.n:
            raise IndexError
        if i == self.at:
            self.at = None
            print("  nested:", next(it), next(it))
        return i


for make in iter, reversed, lambda s: enumerate(iter(s)), lambda s: enumerate(iter(s), 2**63 - 2):
    it = make(Nested(6, 3))
    print(list(it))


# the end of `iter(function, sentinel)`: the sentinel is asked, and a StopIteration of the function ends it too
class Asked:
    def __init__(self, name):
        self.name = name

    def __eq__(self, other):
        print("  asked:", self.name)
        return NotImplemented


print(type(next(iter(lambda: Asked("item"), Asked("sentinel")))).__name__)
numbers = iter([1, 2, 3])
it = iter(lambda: next(numbers), 9)
print(list(it), next(it, "end"))
numbers = iter([4, 9, 5])
it = iter(lambda: next(numbers), 9)
print(list(it), next(it, "end"), list(numbers))


def ends():
    global calls
    calls += 1
    if calls == 1:
        print("  the rest:", list(it))
    return calls


calls = 0
it = iter(ends, 4)
print(next(it, "end"), calls)


# `reversed` ends with any exception, `iter` only with IndexError and StopIteration
class Raises:
    def __init__(self, error):
        self.error = error

    def __len__(self):
        return 3

    def __getitem__(self, i):
        if i == 1:
            raise self.error
        return i


for error in IndexError, StopIteration, ValueError:
    for make in iter, reversed:
        it = make(Raises(error))
        out = []
        for _ in range(4):
            try:
                out.append(next(it, "end"))
            except Exception as e:
                out.append(type(e).__name__)
        print(make.__name__, error.__name__, out)
