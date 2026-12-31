import kept
def count(xs, ys, x):
    xs.append(x)
    return len(ys)
x = [1, 2, 3]
kept.keep(x)
kept.put(0, "a"); print(x, len(x))      # written by a later call, read after
print(x[0]); kept.put(1, "b"); print(x)  # read in between (bit 1 away), written again
x[2] = "c"; kept.put(0, "d"); print(x)   # written by Python in between (bit 2 away), same size
print(count(x, x, 9), x)                 # append while C has a reference
kept.keep(x); kept.put(3, "e"); print(x, count(x, x, 7), x)
kept.drop(); print(count(x, x, 8), x)

# what changes no size moves nothing
x = [1, 2, 3]
def step(name, f):
    kept.keep(x)
    f()
    print(name, kept.same(), x)
step("item", lambda: x.__setitem__(2, "c"))
step("swap", lambda: x.__setitem__(slice(0, 2), [x[1], x[0]]))
step("reverse", x.reverse)
step("slice", lambda: x.__setitem__(slice(None), [6, 5, 4]))
step("pop", x.pop)
step("sort", x.sort)

# C appends in the room that is left, Python in between
class V:
    def __init__(self, n): self.n = n
    def __repr__(self): return f"V{self.n}"
    def __del__(self): ended.append(self.n)
ended = []
x = [V(0)]
kept.keep(x)
for i in range(1, 60, 3):
    x.append(V(i)); kept.more(x, V(i + 1)); assert len(x) == i + 2
    kept.more(x, V(i + 2)); x[i // 2] = x[i // 2]
print(x, len(x), ended)
del x[5:50]
kept.keep(x)  # the items end when C runs (README, Known limits)
print(x, sorted(ended) == list(range(5, 50)))
kept.put(0, None); kept.same(); print(x[:3], ended[-1])
x.clear(); kept.more(x, 1); kept.same(); print(x, len(ended))
x += [2] * 1000; x[500] = 3; kept.more(x, 4); print(len(x), sum(x))
kept.drop()
