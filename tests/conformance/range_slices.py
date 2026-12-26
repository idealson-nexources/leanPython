# Slices of ranges, and slice.indices: where the result stops.
import itertools
V=(None,-12,-3,0,2,5,10)
for a,b,c in itertools.product(V,V,(None,-3,-1,2,4)):
    s=slice(a,b,c); print(s.indices(10), range(10)[s], range(3,30,7)[s], range(9,-9,-4)[s], range(0)[s])
class I:
    def __init__(s,n): s.n=n
    def __index__(s): print("ix",s.n); return s.n
print(range(10)[I(1):I(8):I(3)], slice(I(1),I(8),I(3)).indices(I(20)), range(10**30)[5:10**25:10**20])
for f in (lambda: range(3)[::0], lambda: slice(None,None,0).indices(3), lambda: range(3)["a":], lambda: slice(1,2).indices(-1), lambda: range(3)[1.0]):
    try: f()
    except Exception as e: print(repr(e))
