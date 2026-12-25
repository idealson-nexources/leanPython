# Finalizers that a collection calls, and that look at the variables of the functions that run (f_locals), or change them.
import gc, sys, weakref
ended, refs = [], []
class N:
    def __init__(self, name):
        self.me, self.name = self, name
        refs.append(weakref.ref(self, lambda r: ended.append(name)))
class Looks(N):
    def __del__(self): self.act(self, sys._getframe(1))
def collect(what):
    ended.clear(); gc.collect()
    print(what, sorted(ended))
def both(what):
    # what a finalizer lets go is garbage for this collection or for the next one
    ended.clear(); gc.collect(); gc.collect()
    print(what, sorted(ended))
def make(name, act): Looks(name).act = act

def reads():
    many = [[i] for i in range(6000)]
    x = N("x")
    gc.collect(); gc.collect()
    make("reader", lambda self, f: print("reads", self.name, f.f_code.co_name, sorted(f.f_locals), len(f.f_back.f_locals["many"])))
    collect("read"); collect("again")
    x = None; collect("f_locals may keep it")
    print(sorted(sys._getframe().f_locals)); collect("not any more")
    return len(many)
reads(); collect("ended")

def writes():
    many = [[i] for i in range(6000)]
    x = N("x of writes")
    gc.collect(); gc.collect()
    def act(self, f): f.f_back.f_locals["kept"] = self
    make("kept by f_locals", act)
    collect("written"); collect("again")
    here = sys._getframe().f_locals
    print(sorted(here), here["kept"].name if "kept" in here else None)
    del here; collect("still there"); return len(many)
writes(); collect("with its function")

def exec_():
    many = [[i] for i in range(6000)]
    names = {"make": make, "gc": gc, "N": N, "both": both, "many": many}
    names["act"] = lambda self, f: f.f_back.f_locals.update(kept=self, x=None)
    exec('x = N("x of exec"); gc.collect(); gc.collect(); make("kept by a name", act); both("a name for it")', names)
    print(names["kept"].name, names["x"]); collect("nothing more")
    del names["kept"]; collect("and the name")
exec_()

def collects():
    # a finalizer that asks for a collection: there is one already
    many = [[i] for i in range(6000)]
    x = N("x of collects")
    gc.collect(); gc.collect()
    make("collector", lambda self, f: print("asked in a finalizer:", gc.collect(), len(f.f_back.f_locals["many"])))
    collect("asked"); x = None; collect("after it")
collects(); collect("the end")
