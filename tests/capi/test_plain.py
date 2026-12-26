import gc, plain, weakref
for n in 0, 10, 3000, 200000, 1 << 20, 50 << 20:
    p = plain.make(n); print(p, len(p), p() is p, p in [p], {p: 1}[p], type(p).__name__)
    q = plain.make(n, p); print(plain.held(q) is p, plain.held(q))
    w = weakref.ref(p); print(w() is p); del p; print(w() is None); del q; print(w() is None, plain.count())
    t = plain.several(n); print(t); u = t[2][0]; del t; gc.collect(); print(u, plain.count()); del u; print(plain.count())
l = [plain.make(150000 + i) for i in range(200)]; print(sum(map(len, l)), plain.count()); l[1:] = []; gc.collect(); print(plain.count())
l.append(plain.make(1 << 20, l)); print(len(gc.get_objects()) > 0, plain.held(l[1]) is l)
