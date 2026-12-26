"""Ctrl-C at any moment of a `with`: what was entered is left, once."""
import os, random, signal, threading, time

lock, stop, armed = threading.Lock(), [], []


def ring():
    r = random.Random()
    while not stop:
        time.sleep(r.random() * 0.0005)
        if armed: armed.pop(); os.kill(os.getpid(), signal.SIGINT)


def empty():
    while True:
        with lock: pass


def full():
    while True:
        with lock:
            x = abs(1)
            y = [x]


def named():
    while True:
        with lock as x: x = 1


def nested():
    r = threading.RLock()
    while True:
        with r, lock: pass


def jumps():
    for i in range(10 ** 9):
        with lock: continue


def generator():
    while True:
        with lock:
            yield 1
            x = abs(1)


def through():
    i = generator()
    try:
        for x in i: pass
    finally: i.close()


t = threading.Thread(target=ring); t.start()
for f in empty, full, named, nested, jumps, through:
    lost = came = 0
    for _ in range(400):
        try:
            armed.append(1)
            f()
        except KeyboardInterrupt:
            came += 1
            if lock.locked(): lost += 1; lock.release()
    print(f.__name__, came, "lost", lost)
stop.append(1); t.join()
