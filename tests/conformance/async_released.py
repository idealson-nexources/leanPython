import sys, gc, asyncio
class G:
    def __init__(s, n="g", k=2): s.n = n; s.k = k
    def __del__(s): print("freed", s.n)
    def __aiter__(s): return s
    async def __anext__(s):
        s.k -= 1
        if s.k < 0: raise StopAsyncIteration
        return s.k
    async def __aenter__(s): return s
    async def __aexit__(s, *a): return s.n == "eat"
def run(f):
    print("==", f.__name__)
    try: f().send(None)
    except StopIteration: pass
    except Exception as e: print(type(e).__name__)
async def brk():
    async for x in G(): break
    print("end")
async def full():
    async for x in G(): pass
    print("end")
async def els():
    async for x in G(): pass
    else: print("else")
    print("end")
async def exc():
    try:
        async for x in G(): 1 / 0
    except ZeroDivisionError: print("handler")
    print("end")
async def ret():
    def f(): print("ret value")
    async for x in G(): return f()
async def cont():
    for i in range(2):
        async for x in G(str(i)): continue
        print("next")
    print("end")
async def wit():
    async with G(): print("in")
    print("end")
async def wit2():
    async with G("a"), G("b") as b: print("in")
    print("mid"); del b; print("end")
async def witexc():
    async with G("eat"): 1 / 0
    print("end")
async def witexc2():
    try:
        async with G("no"): 1 / 0
    except ZeroDivisionError: print("handler")
    print("end")
async def comp():
    l = [x async for x in G()]; print("a"); s = {x async for x in G("s")}; print("b"); d = {x: 1 async for x in G("d")}; print("c"); 
    print([x for y in [1] async for x in G("in")], "end")
async def genx():
    g = (x async for x in G("gx")); print("made")
    async for x in g: pass
    print("done"); del g; print("end")
async def nested():
    async for x in G("o", 2):
        async for y in G("i"): break
        print("inner")
    print("end")
async def retw():
    async with G("w"): return print("r")
for f in brk, full, els, exc, ret, cont, wit, wit2, witexc, witexc2, comp, genx, nested, retw: run(f)
ids = []
async def ex(): yield 42
sys.set_asyncgen_hooks(lambda a: ids.append(id(a)), lambda a: ids.append((id(a), a.__name__)))
a = ex(); i = id(a)
try: a.asend(None).send(None)
except StopIteration: pass
del a; gc.collect(); print(ids[0] == ids[1][0] == i, ids[1][1])
