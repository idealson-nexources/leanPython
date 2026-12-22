# Variables freed together with their Tcl interpreter: they still use it.
import gc
try:
    import tkinter
except ImportError:
    print("ok")
    raise SystemExit
for i in range(20):
    pre=[tkinter.StringVar.__new__(tkinter.StringVar) for k in range(5)]
    t=tkinter.Tcl(); 
    for k,x in enumerate(pre): x.__init__(t,'x',f'v{k}')
    post=[tkinter.StringVar(t,'x',f'w{k}') for k in range(5)]
    t.me=t; t.vs=pre; t.ws=post
    del t,pre,x,post; gc.collect()
# without a cycle through the variables
t=tkinter.Tcl(); h=[t.tk, tkinter.StringVar(t)]; h.append(h); del t,h; gc.collect()
print('ok')
