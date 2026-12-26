# `opcode` events of a function that waits while one that it calls begins to trace
import sys

events = []


def tracer(frame, event, arg):
    frame.f_trace_opcodes = True
    if frame.f_code.co_name in WATCHED:
        line = frame.f_lineno
        events.append((frame.f_code.co_name, event, line and line - frame.f_code.co_firstlineno, frame.f_lasti))
    return tracer


def begin():
    sys.settrace(tracer)
    sys._getframe().f_back.f_trace = tracer


def begin_and_raise():
    sys.settrace(tracer)
    sys._getframe().f_back.f_trace = tracer
    raise RuntimeError


def plain():
    x = 1
    begin()
    y = x + 1
    return y


def raised():
    try:
        begin_and_raise()
    except RuntimeError:
        pass


def looped():
    total = 0
    for i in range(3):
        if i == 1:
            begin()
        total += i
    return total


def generator():
    yield 1
    begin()
    yield 2
    yield 3


class Holder:
    def start(self):
        sys.settrace(tracer)
        sys._getframe().f_back.f_trace = tracer

    def go(self):
        self.start()
        return [1, 2][0]


def exhaust():
    return list(generator())


WATCHED = {"plain", "raised", "looped", "generator", "go"}
# CPython tells of instructions from the first `sys.settrace` after `f_trace_opcodes` was set: `plain` goes twice
for f in plain, plain, raised, looped, exhaust, Holder().go:
    events.clear()
    r = f()
    sys.settrace(None)
    print(f.__name__, r, sum(e[1] == "opcode" for e in events), len(events))
    for e in events:
        print("  ", *e)
print(plain.__code__.co_names, Holder.go.__code__.co_names)
