# many objects of many sizes made and dropped in a random order; waves that grow and shrink
import random,sys
r=random.Random(5); N=60000
def make(k,n):
    if k==0: return "x"*n
    if k==1: return bytes(n)
    if k==2: return tuple(range(n&31))
    if k==3: return [None]*(n&127)
    if k==4: return {i:i for i in range(n&15)}
    if k==5: return float(n)
    return object()
class O:
    def __init__(s,a,b): s.a=a; s.b=b
ks=[(r.randrange(7),min(int(r.expovariate(1/120)),4000)) for _ in range(4096)]
slots=[None]*N
for i in range(700000):
    k,n=ks[i&4095]; slots[(i*7919+i//3)%N]=make(k,n)
for w in range(4):
    big=[O(make(*ks[i&4095]),i) for i in range(120000)]
    keep=big[::10]; del big
    big=[make(*ks[(i*5)&4095]) for i in range(120000)]
    del big
