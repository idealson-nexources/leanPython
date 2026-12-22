import threading, queue
from concurrent.futures import ThreadPoolExecutor
lk=threading.Lock(); n=0
def w(k):
    global n
    for _ in range(100):
        with lk: n+=k
ts=[threading.Thread(target=w,args=(i,)) for i in range(4)]
[t.start() for t in ts]; [t.join() for t in ts]; print(n)
with ThreadPoolExecutor(3) as ex: print(list(ex.map(lambda x:x*x,range(5))), ex.submit(pow,2,5).result())
e=threading.Event(); t=threading.Thread(target=e.set); t.start(); print(e.wait(), e.wait(1))
q=queue.Queue(1); q.put(1)
for f in (lambda:q.put(2,timeout=.01), lambda:q.put_nowait(3), lambda:(q.get(),q.get(timeout=.01))):
    try: f()
    except Exception as x: print(type(x).__name__)
print(threading.Event().wait(.01), threading.Lock().acquire(False))
