import firm
def text(s): return ''.join([c for c in s])
names = ['alpha1', 'beta22', 'gamma3', 'delta4', 'eps555']
def new(): return {text(n): i for i, n in enumerate(names)}
for _ in range(4):
    a = {}; a.update(new())
    print(firm.firm(a, new()))
    d = {}
    for n in names[:3]: d[text(n)] = 0
    print(firm.firm(d, new()), list(d.items()))
import json
for how in 0, 1:
    for _ in range(3): json.loads('{"alpha1": 1, "beta22": 2, "gamma3": 3, "delta4": 4}')
    d = json.loads('{"alpha1": 1, "beta22": 2}')
    print(firm.put(d, text('gamma3'), how), firm.put(d, text('delta4'), how), firm.put(d, 'gamma3x', how), d)
