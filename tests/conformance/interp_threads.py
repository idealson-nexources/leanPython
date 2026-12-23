# threads that make, run and end interpreters while others compute: only one of them may run at a time
import threading
import _xxsubinterpreters as interps

ROUNDS = 6
code = "import sys\nt = [str(i) for i in range(300)]\nassert len(set(t)) == 300 and sys.modules is not None"
problems = []
ended = []


def maker(k):
    try:
        for n in range(ROUNDS):
            i = interps.create()
            interps.run_string(i, code)
            t = threading.Thread(target=interps.destroy, args=(i,))
            t.start()
            t.join()
            ended.append((k, n))
    except BaseException as e:
        problems.append(repr(e))


def worker(stop, sums):
    while not stop.is_set():
        d = {}
        for i in range(500):
            d[str(i)] = [i, (i,)]
        sums.add(sum(v[0] + v[1][0] for v in d.values()))


stop, sums = threading.Event(), set()
workers = [threading.Thread(target=worker, args=(stop, sums)) for _ in range(2)]
makers = [threading.Thread(target=maker, args=(k,)) for k in range(4)]
for t in workers + makers:
    t.start()
for t in makers:
    t.join()
stop.set()
for t in workers:
    t.join()
print(problems, sorted(ended) == [(k, n) for k in range(4) for n in range(ROUNDS)], sums)
print([int(i) for i in interps.list_all()], int(interps.get_current()))
