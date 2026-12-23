# Small points of os, fcntl, _thread and bytearray, as CPython answers them.
import fcntl, os, threading, warnings


def show(f, *a):
    try:
        print(f(*a))
    except Exception as e:
        print(type(e).__name__, e)


class File:
    def __init__(self, n):
        self.n = n

    def fileno(self):
        return self.n


for n in (2 ** 31, -2 ** 31 - 1):
    show(fcntl.fcntl, File(n), fcntl.F_GETFD)
print(os.major(-1), os.minor(-1), os.makedev(-1, -1))
show(os.major, -2)
show(os.makedev, 2 ** 32, 1)


class Same:
    def __eq__(self, other):
        return True

    def __repr__(self):
        return "same"


class Loc(threading.local):
    pass


show(Loc().__setattr__, Same(), 2)


def fork():
    with warnings.catch_warnings(record=True) as ws:
        warnings.simplefilter("always")
        pid = os.fork()
        if pid == 0:
            os._exit(len(ws))
        print(os.waitpid(pid, 0)[1], [w.category.__name__ for w in ws])


fork()
go = threading.Event()
t = threading.Thread(target=go.wait)
t.start()
fork()
go.set()
t.join()

b = bytearray(b"ab")
with memoryview(b):
    for f in (lambda: b.__iadd__(b"c"), lambda: b.__imul__(2), lambda: b.__iadd__(b""), lambda: b.__imul__(1)):
        show(f)
b += b"c"
b *= 2
print(b)
