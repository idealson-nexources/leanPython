# The collector turned off and on again and again, for a moment each time, as greenlet does at each change of stack: cycles are freed all the same.
import gc
import sys


class Node:
    alive = most = 0

    def __init__(self):
        self.me = self
        Node.alive += 1
        if Node.alive > Node.most:
            Node.most = Node.alive

    def __del__(self):
        Node.alive -= 1


class Other:
    pass


def check(name, turn, n=400_000):
    gc.collect()
    Node.most = Node.alive = 0
    for _ in range(n):
        turn()
    print(name, "bounded" if Node.most < 200_000 else f"{Node.most} alive")


def after():
    gc.disable()
    gc.enable()
    Node()


def within():
    gc.disable()
    Node()
    gc.enable()
    # CPython looks at the count only when it makes an object while the collector is on
    Other()


def around():
    Node()
    if gc.isenabled():
        gc.disable()
        gc.enable()


def on():
    gc.enable()
    Node()


def threshold():
    gc.set_threshold(5000)
    Node()


def never():
    gc.set_threshold(0)
    Node()
    gc.set_threshold(5000)
    Other()


gc.set_threshold(5000)
for turn in after, within, around, on, threshold, never, Node:
    check(turn.__name__, turn)


# a program that turns it on may wait for it
def wait(name):
    seen = []
    gc.callbacks.append(lambda phase, info: seen.append(phase))
    kept = []
    while not seen and len(kept) < 10_000:
        kept.append([])
    print(name, "a collection comes" if seen else "no collection")
    gc.callbacks.clear()


gc.collect()
gc.disable()
wait("disabled")
gc.enable()
wait("enabled")
gc.collect()
gc.set_threshold(0)
wait("threshold 0")
gc.set_threshold(3000)
wait("threshold 3000")
gc.set_threshold(5000)

# none while it is off, and what was made then counts when it is on again
gc.collect()
Node.most = Node.alive = 0
seen = []
gc.callbacks.append(lambda phase, info: seen.append(phase))
gc.disable()
for _ in range(300_000):
    Node()
print("off", Node.alive, seen, gc.get_count()[0] >= 300_000)
gc.enable()
print("on", gc.isenabled())
for _ in range(3000):
    Node()
print("later", Node.alive < 10_000, seen[:2], gc.get_count()[0] < 100_000)
gc.callbacks.clear()

# never when the program wants none
gc.set_threshold(0)
gc.collect()
Node.most = Node.alive = 0
for _ in range(300_000):
    within()
print("threshold 0", Node.alive)
gc.set_threshold(700, 10, 10)
print(gc.get_threshold(), gc.collect() >= 300_000, Node.alive)
