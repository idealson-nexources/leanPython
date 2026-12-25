# loop.py SETUP EXPRESSION: the memory (KB) while the expression is evaluated again and again, e.g. loop.py "import orjson" "orjson.loads('{\"c\": 1.5}')"
import sys, gc
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
import time
exec(sys.argv[1]); f = eval("lambda: " + sys.argv[2])
t=time.time(); n=0
while time.time()-t<1.5: f(); n+=1
gc.collect(); a=[rss()]
for _ in range(4):
    for _ in range(n*2): f()
    gc.collect(); a.append(rss())
print(sys.argv[2], n*8, round((a[-1]-a[0])*1024/(n*8),1), a)
