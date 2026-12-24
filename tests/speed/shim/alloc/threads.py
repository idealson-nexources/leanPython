# four threads that make and drop, and objects that one thread makes and another drops
import threading,queue
def churn(k):
    l=[None]*5000
    for i in range(120000): l[(i*31)%5000]=(i,"a"*(i%200),[i]*(i%20))
q=queue.SimpleQueue()
def give():
    for i in range(60000): q.put([(i,str(i),bytes(i%300))])
    q.put(None)
def take():
    while q.get() is not None: pass
ts=[threading.Thread(target=churn,args=(k,)) for k in range(4)]+[threading.Thread(target=give),threading.Thread(target=take)]
for t in ts: t.start()
for t in ts: t.join()
for _ in range(40):
    ts=[threading.Thread(target=lambda:[str(i) for i in range(2000)]) for _ in range(8)]
    for t in ts: t.start()
    for t in ts: t.join()
