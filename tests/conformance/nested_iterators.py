import itertools, threading, operator
def t(n, f, how):
    i = iter([1])
    for k in range(n): i = f(i, k)
    try: r = how(i)
    except RecursionError as e: r = "RecursionError " + str(e)
    print(r if not isinstance(r, list) else len(r), end="; ")
    del i
def go(n):
    c = itertools.chain
    for f in lambda i, k: c(i, [k]), lambda i, k: c([k], i), lambda i, k: c.from_iterable([i, [k]]), lambda i, k: c.from_iterable(iter([i])):
        for h in next, list, sum, tuple, max, set, lambda i: [x for x in i]:
            r = t(n, f, (lambda i, h=h: h(i) if h is not set else len(h(i))) if h is not tuple else (lambda i: len(tuple(i))))
    print()
go(40); go(1500)
th = threading.Thread(target=go, args=(700,)); th.start(); th.join()
