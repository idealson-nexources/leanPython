# The object of a frame, made to call a trace function, counts for the collector: a collection may begin in the trace function.
import gc, sys
def trace(frame, event, arg):
    pass
def told(phase, info):
    global seen
    gc.callbacks.remove(told)
    f = sys._getframe(); names = []
    while f: names.append(f.f_code.co_name); f = f.f_back
    print(phase, names)
    seen = sys._getframe().f_back.f_back
def numbers():
    while True: yield 1
def go():
    global seen
    seen = None
    gc.disable()
    g = numbers(); next(g)
    gc.collect(); gc.set_threshold(1, 0, 0)
    sys.settrace(trace); gc.callbacks.append(told); gc.enable()
    next(g)
    sys.settrace(None)
    print(g.gi_frame is seen)
old = gc.get_threshold()
for _ in range(3):
    go(); gc.set_threshold(*old)
