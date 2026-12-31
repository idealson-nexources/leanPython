# A loop whose bound is past the end of the list: every place is written, then `IndexError` comes out of the loop and of the call (`KernelFill.lean`).
# And `n = a + b; n += b` around the sizes where an integer changes its form.
def fill(xs, i, n):
    while i < n:
        xs[i] = i
        i += 1
    return xs


def added(a, b):
    n = a + b
    n += b
    return n


for size in range(4):
    for i in range(size + 1):
        for n in (-1, 0, 1, 3, 4, 2 ** 70):
            xs = ['old'] * size
            try:
                print(size, i, n, fill(xs, i, n) is xs, xs)
            except IndexError as e:
                print(size, i, n, repr(e), xs)

near = [s * 2 ** e + d for e in (0, 30, 31, 62, 63, 64) for s in (1, -1) for d in (-1, 0, 1)]
for a in near[::5]:
    for b in near[::3]:
        print(a, b, added(a, b))
print(added('a', 'b'), added([1], [2]), added(True, True), added(1.5, 2))
