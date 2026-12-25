import gc, socket, unicodedata, _socket
import gone
print(socket.CAPI is _socket.CAPI, repr(socket.CAPI)[:32])

c = unicodedata._ucnhash_CAPI
for i in range(3):
    print(gone.show(c), gone.same(c) is c, gone.same(c) == c)
    gc.collect()
    keep = [bytes(40 + i) for i in range(300)]
    print(gone.show(c), repr(c)[:44])

seen = []
for i in range(3):
    row = gone.grow(lambda r: seen.append((len(r), r[0], r[1])), 3000)
    keep = [tuple(range(j % 50)) for j in range(300)]
    gc.collect()
    print(type(row).__name__, len(row), row[0], row[-1], sum(row), seen.pop())
    row = None
gc.collect()
print("end")
