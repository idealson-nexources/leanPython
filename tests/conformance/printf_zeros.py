# Halves that round to a zero: the C library of macOS leaves this zero at the end.
for x in 1505.0, 2505.0, 205.0, 1005.0, 100500.0, 1.5e22, 10.5, 0.5, 100.0, 0.0, 1e300, 20000005.0:
    print(*["%.*g" % (p, x) for p in range(8)], *[format(-x, f) for f in (".1g", ".2g", ".3g", "#.3g", ".3G", ".3", ".2n")], "%#.3g" % x, "%.3e" % x)
print(1505j.__format__(".3g"), format(complex(2505, 205), ".2g"))
# written as a program does: with a constant, with a variable, in a longer text, for bytes
x = 1505.0
print("%.3g" % 1505.0, "%.3g" % x, "%#.3g" % x, "%.6g" % 12300050.0, "%G" % 1e6, "a %.3g b %s" % (x, x), "%8.3g|%-8.3g|%+.3g" % (x, x, x), b"%.3g" % x, f"{x:.3g} {x:8.3g}", "{:.3g}".format(x))
