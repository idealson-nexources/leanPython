import gc
import guest

n = guest.make()
for i in range(n):
    x = guest.get(i)
    print(i, type(x).__name__, x, x is guest.get(i))
    del x
print("words touched:", guest.touched())
t = guest.get(4)
print(t[0] is guest.get(0), t[1] is guest.get(1), [*t], t + (1,), {guest.get(6): 1}["xyz"])
guest.get(7)[1].append("kept")
print(guest.get(7), guest.get(7)[1] is guest.get(7)[1])
r = guest.read("xyz")
print(r[:9], r[9] == hash(b"abc"), sorted(map(str, r[10])), r[11])
print(guest.call(lambda *a: a), guest.call(max.__class__ and (lambda a, b, c: (c, b, a))))
guest.many()
gc.collect()
print("words touched:", guest.touched())
guest.change()
print([guest.get(i) for i in range(n)])
gc.collect()
print("words touched:", guest.touched())
