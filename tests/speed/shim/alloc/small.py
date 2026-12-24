# small objects only: calls, tuples, numbers, trees
class T:
    __slots__=('l','r')
    def __init__(s,l,r): s.l=l; s.r=r
def tree(d): return T(tree(d-1),tree(d-1)) if d else None
for _ in range(12): tree(14)
long=tree(15); d={}
for i in range(300000): d[i%5000]=(i,str(i),float(i))
s=0
for i in range(300000): s+=len((i,i+1,(i,)))
