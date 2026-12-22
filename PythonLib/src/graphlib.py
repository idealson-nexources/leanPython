class CycleError(ValueError):
    pass


class TopologicalSorter:
    def __init__(self, graph=None):
        self._pred, self._succ, self._ready, self._n = {}, {}, None, 0
        for k, v in (graph or {}).items():
            self.add(k, *v)

    def add(self, node, *predecessors):
        if self._ready is not None:
            raise ValueError("Nodes cannot be added after a call to prepare()")
        self._pred.setdefault(node, 0)
        self._succ.setdefault(node, [])
        for p in predecessors:
            self._pred.setdefault(p, 0)
            self._succ.setdefault(p, []).append(node)
            self._pred[node] += 1

    def _cycle(self):
        state = {}
        for start in self._pred:
            if start in state:
                continue
            path, its = [start], [iter(self._succ[start])]
            state[start] = 1
            while its:
                for s in its[-1]:
                    if state.get(s) == 1:
                        return path[path.index(s):] + [s]
                    if s not in state:
                        state[s] = 1
                        path.append(s)
                        its.append(iter(self._succ[s]))
                        break
                else:
                    its.pop()
                    state[path.pop()] = 2

    def prepare(self):
        if self._ready is not None:
            raise ValueError("cannot prepare() more than once")
        self._ready = [k for k, n in self._pred.items() if n == 0]
        self._out = set()
        c = self._cycle()
        if c:
            raise CycleError("nodes are in a cycle", c)

    def _check(self):
        if self._ready is None:
            raise ValueError("prepare() must be called first")

    def get_ready(self):
        self._check()
        r = tuple(self._ready)
        self._ready.clear()
        self._out.update(r)
        return r

    def is_active(self):
        self._check()
        return bool(self._ready or self._out)

    __bool__ = is_active

    def done(self, *nodes):
        self._check()
        for n in nodes:
            if n not in self._pred:
                raise ValueError(f"node {n!r} was not added using add()")
            if n not in self._out:
                raise ValueError(f"node {n!r} was not passed out (still not ready)" if self._pred[n] >= 0 else f"node {n!r} was already marked done")
            self._out.discard(n)
            self._pred[n] = -1
            for s in self._succ[n]:
                self._pred[s] -= 1
                if self._pred[s] == 0:
                    self._ready.append(s)

    def static_order(self):
        self.prepare()
        while self.is_active():
            r = self.get_ready()
            yield from r
            self.done(*r)
