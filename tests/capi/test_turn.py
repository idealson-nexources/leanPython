import ctypes, sys, threading, turn

free, kept = ctypes.CDLL(turn.__file__), ctypes.PyDLL(turn.__file__)
F, PF = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.c_int), ctypes.PYFUNCTYPE(ctypes.c_int, ctypes.c_int)
count = [0]

def called():
    count[0] += 1
turn.set_call(called)

def more(n):
    called()
    turn.Ender(1)
    return n + 1
cb, pcb = F(more), PF(more)

# one thread
print("ask", free.ask(1), kept.ask(1))
print("through", free.through(cb, 3), kept.through(cb, 3))
print("away", kept.away(cb, 5))
print("in Python", kept.through(pcb, 4))

# a thread that C starts, before any of Python: a loop that never waits lets it come in, by itself or through ctypes, and it leaves no state
for f in free.ask, cb:
    count[0] = 0
    turn.later(ctypes.cast(f, ctypes.c_void_p).value)
    while count[0] < 2: pass
    print("loop, states", turn.states())

print("kept at the end of a thread", [turn.kept() for _ in range(3)])

# several ones, which drop objects whose end asks for the lock
class Local:
    def __init__(self): self.e = turn.Ender(3)
    def __del__(self):
        self.r = free.ask(1), kept.ask(1), free.through(cb, 1), kept.away(cb, 1)
        if self.r != (10, 111, 10, 10): print("in a finalizer", self.r)

local = threading.local()
bad = []
def work(own):
    local.x = Local()
    for i in range(30):
        turn.region()
        turn.Ender(i % 3)
        r = free.ask(i % 2), kept.ask(i % 2), free.through(cb, i), kept.through(cb, i), kept.away(cb, i)
        if r != (10, 111, 10, 111, 10): bad.append(r)
        turn.region()
    own.clear()

sys.setswitchinterval(1e-5)
for tour in range(4):
    ts = [threading.Thread(target=work, args=([turn.Ender(1), Local()],)) for _ in range(5)]
    for t in ts: t.start()
    print("threads of C", turn.threads())
    for t in ts: t.join(60)
    print("ended", not any(t.is_alive() for t in ts))
print("bad", bad[:3], "clashes", turn.clashes())

# what C may ask without the lock, while Python counts the same objects
count[0] = 0
turn.begin()
while turn.progress() != (0, 400): text = "".join([str(i) for i in range(50)])
print("without the lock", len(text), count[0], "clashes", turn.clashes())

# the child of a fork, with threads or without: it has the lock, and can give it to a thread of its own
def inside():
    out = []
    t = threading.Thread(target=lambda: out.append((free.ask(1), kept.ask(1))))
    t.start(); t.join(20)
    return out == [(10, 111)]
print("child", turn.child(inside))
go = threading.Event()
t = threading.Thread(target=go.wait); t.start()
print("child", turn.child(inside))
go.set(); t.join()
print("clashes", turn.clashes())
