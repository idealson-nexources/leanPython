# The same expression on the same small tree, for 90 seconds: the memory must not grow (40 bytes lost by each call).
import gc,time
from lxml import etree
def rss(): return int(next(l for l in open("/proc/self/status") if l.startswith("VmRSS")).split()[1])
d=etree.fromstring("<r><a/></r>"); f=lambda: d.xpath("//a"); t=time.time(); n=0; o=[]
while time.time()-t<90:
    for _ in range(100000): f()
    n+=100000; o.append(rss())
print(n,"calls, KB:",o[::max(1,len(o)//12)], "bytes per call", (o[-1]-o[0])*1024//(n-100000))
