# numbers without measure where a length or a number of digits is asked for
for f in (lambda: (5).to_bytes(10**29), lambda: (5).to_bytes(2**63), lambda: (5).to_bytes(-1), lambda: (5).to_bytes(2**45), lambda: (5).to_bytes(True), lambda: (-5).to_bytes(3, signed=True),
          lambda: round(15, -1), lambda: round(25, -1), lambda: round(-5, -1), lambda: round(5, -2), lambda: round(50, -2), lambda: round(51, -2), lambda: round(150, -2), lambda: round(1, -40), lambda: round(-(10**29), -29), lambda: round(6 * 10**29, -30), lambda: round(5 * 10**29, -30), lambda: round(15 * 10**29, -30), lambda: round(0, -5), lambda: round(8, -1), lambda: round(4, -1)):
    try: print(f())
    except Exception as e: print(type(e).__name__, e)
