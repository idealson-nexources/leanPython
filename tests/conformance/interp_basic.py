# what an interpreter does stays there: modules, settings, handlers, finalizers; channels; one interpreter per thread
import _xxsubinterpreters as si, _xxinterpchannels as ch, threading, sys, os, textwrap, gc, time
sys.stdout.reconfigure(line_buffering=True)  # interpreters have their own buffers: keep the order
sys.path.append('/x'); import json; json.MARK=1
i=si.create(); print(si.get_current(), len(si.list_all()))
r,w=os.pipe()
si.run_string(i,textwrap.dedent('''
import sys, os, json, warnings, atexit, codecs
os.write(w, repr(('/x' in sys.path, hasattr(json,'MARK'), __name__, sorted(k for k in globals() if k[0]!='_'))).encode())
sys.setrecursionlimit(500); warnings.simplefilter('error')
import builtins; builtins.HELLO=1
codecs.register({}.get)
class C:
    def __del__(s): os.write(w,b' del-'+str(__name__).encode())
c=C(); c.me=c
atexit.register(lambda: os.write(w,b' atexit'))
'''),dict(w=w)); print(os.read(r,1000))
import builtins, warnings
print(hasattr(builtins,'HELLO'), sys.getrecursionlimit(), bool(warnings.filters) and warnings.filters[0][0])
si.run_string(i,"print(c.me is c, x) if 'x' in globals() else print('no x', flush=True)")
try: si.run_string(i,"1/0")
except si.RunFailedError as e: print(type(e).__name__, e)
c=ch.create(); ch.send(c,b'abc'); ch.send(c,42); ch.send(c,'é'); ch.send(c,None); print(ch.recv(c),ch.recv(c),ch.recv(c),ch.recv(c))
try: ch.send(c,[1])
except ValueError as e: print(e)
gc.collect(); si.destroy(i); print(os.read(r,100), len(si.list_all()))
def work(k):
    r,w=os.pipe()
    j=si.create()
    si.run_string(j,"import math\nt=0\nfor q in range(20000): t+=q*k\nimport os\nos.write(w,str(t).encode())",dict(k=k,w=w)); res.append(int(os.read(r,99))); si.destroy(j)
res=[]; ts=[threading.Thread(target=work,args=(k,)) for k in range(6)]
[t.start() for t in ts]; [t.join() for t in ts]
print(sorted(res), len(si.list_all()))
