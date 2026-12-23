# messages for numbers that do not fit in an array, and an empty dictionary for zlib
import array, zlib
for v in 200, 32767, 32768, 70000, 2**31, 2**70, -200, -40000, -2**31, -2**31 - 1, -2**70:
    for c in "bBhHiIlLqQ":
        try: array.array(c, [v]); print(c, v, "ok")
        except Exception as e: print(c, v, type(e).__name__, e)
print(zlib.compressobj(zdict=b"").flush())
