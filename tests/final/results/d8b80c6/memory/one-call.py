# the memory is spent inside one call of a built-in function: CPython raises MemoryError
import resource, sys, itertools, collections
resource.setrlimit(resource.RLIMIT_AS, (400 << 20,) * 2)
big = itertools.count(1 << 70)
W = {"tee": lambda: any(map(lambda x: 0, itertools.tee(itertools.repeat(0))[0])), "tee-fast": lambda: (lambda t: any(t[0]))(itertools.tee(itertools.repeat(0))),
 "list": lambda: list(big), "set": lambda: set(big), "dict.fromkeys": lambda: dict.fromkeys(big), "deque": lambda: collections.deque(big),
 "sorted": lambda: sorted(big), "tuple": lambda: tuple(zip(big, big)), "extend": lambda: [].extend(map(str, big)), "join": lambda: "".join(map(str, big)),
 "Counter": lambda: collections.Counter(big), "product": lambda: list(itertools.product(range(3000), repeat=2)) and list(itertools.product(range(9000), repeat=2)),
 "permutations": lambda: list(itertools.permutations(range(12))), "split": lambda: ("a " * 30000000).split(), "groupby": lambda: list(map(list, itertools.batched(big, 3)))}
try: r = W[sys.argv[1]]()
except MemoryError: r = None; print("MemoryError")
else: print("no error")
