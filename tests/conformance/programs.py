def sieve(n):
    p = [True] * (n + 1)
    p[0] = p[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if p[i]:
            for j in range(i * i, n + 1, i): p[j] = False
    return [i for i, v in enumerate(p) if v]
print(len(sieve(20000)))
def queens(n, row=0, cols=(), d1=(), d2=()):
    if row == n: return 1
    return sum(queens(n, row + 1, cols + (c,), d1 + (row - c,), d2 + (row + c,)) for c in range(n) if c not in cols and row - c not in d1 and row + c not in d2)
print(queens(6))
def qs(a): return a if len(a) < 2 else qs([x for x in a[1:] if x < a[0]]) + [a[0]] + qs([x for x in a[1:] if x >= a[0]])
print(qs([5, 3, 8, 1, 9, 2]))
memo = {}
def collatz(n):
    c = 0
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1; c += 1
    return c
print(max(range(1, 2000), key=collatz))
words = "the quick brown fox jumps over the lazy dog the end".split()
freq = {}
for w in words: freq[w] = freq.get(w, 0) + 1
for w, c in sorted(freq.items(), key=lambda kv: (-kv[1], kv[0]))[:3]: print(f"{w:<8}{c:>3}")
def depth(n): return 0 if n == 0 else 1 + depth(n - 1)
print(depth(900))
def inf(): return inf()
try: inf()
except RecursionError as e: print("RecursionError")
class Stack:
    def __init__(self): self._d = []
    def push(self, x): self._d.append(x); return self
    def __iter__(self): return iter(self._d[::-1])
print(list(Stack().push(1).push(2)))
total = 0
for i in range(200000): total += i & 7
print(total)
import heapq
def dijkstra(g, s):
    dist = {s: 0}; pq = [(0, s)]
    while pq:
        d, u = heapq.heappop(pq)
        if d > dist.get(u, float("inf")): continue
        for v, w in g[u]:
            if d + w < dist.get(v, float("inf")): dist[v] = d + w; heapq.heappush(pq, (d + w, v))
    return dist
print(dijkstra({"a": [("b", 1), ("c", 4)], "b": [("c", 2)], "c": []}, "a"))
