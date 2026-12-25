# A thread waits for a socket or a pipe, and another one closes the object; the system gives the number of the descriptor to another file.
# When the first goes on, it asks the object again, which is closed: it must not touch the other file.
import io
import os
import socket
import threading
import time


def waits(tid):
    """Is the thread in a call of the system that waits, other than for its turn (futex)?"""
    try:
        with open(f"/proc/self/task/{tid}/syscall") as f:
            call = f.read().split()[0]
    except OSError:
        time.sleep(0.5)
        return True
    return call not in ("running", "202", "-1")


def later(f):
    out = []
    tid = []

    def run():
        tid.append(threading.get_native_id())
        try:
            out.append(f())
        except Exception as e:
            out.append(f"{type(e).__name__}: {e}")
    t = threading.Thread(target=run)
    t.start()
    while not tid or not waits(tid[0]):
        time.sleep(0.01)
    return t, out


def stolen(name, call):
    a, b = socket.socketpair()
    c, d = socket.socketpair()
    a.settimeout(20)
    t, out = later(lambda: call(a))
    n = a.fileno()
    a.close()
    os.dup2(c.fileno(), n)
    d.send(b"for another")
    b.send(b"x")
    t.join()
    c.settimeout(1)
    print(name, out, c.recv(100))
    os.close(n)


stolen("recv", lambda s: s.recv(100))
stolen("recv_into", lambda s: s.recv_into(bytearray(100)))
stolen("recvfrom", lambda s: s.recvfrom(100))
stolen("recvfrom_into", lambda s: s.recvfrom_into(bytearray(100)))
stolen("recvmsg", lambda s: s.recvmsg(100))
stolen("recvmsg_into", lambda s: s.recvmsg_into([bytearray(100)]))


def sent(name, call):
    a, b = socket.socketpair()
    c, d = socket.socketpair()
    a.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, 4096)
    a.settimeout(20)
    t, out = later(lambda: call(a, b"z" * 3000000))
    n = a.fileno()
    a.close()
    os.dup2(c.fileno(), n)
    b.settimeout(1)
    try:
        while b.recv(65536):
            pass
    except TimeoutError:
        pass
    t.join()
    d.setblocking(False)
    try:
        print(name, out, "to another:", len(d.recv(1000000)))
    except BlockingIOError:
        print(name, out, "to another: nothing")
    os.close(n)


def fill(s, data):
    while True:
        s.send(data)


sent("sendall", lambda s, data: s.sendall(data))
sent("send", fill)


def accepted():
    s, s2 = socket.socket(), socket.socket()
    for x in s, s2:
        x.bind(("127.0.0.1", 0))
        x.listen()
    s.settimeout(20)
    here = s.getsockname()
    t, out = later(lambda: s.accept()[1] and "accepted")
    client = socket.create_connection(s2.getsockname())
    n = s.fileno()
    # the thread that waits is awake as soon as somebody connects: no turn may be given between that and the close
    k = socket.socket()
    k.setblocking(False)
    dup = os.dup(n)
    s.close()
    os.dup2(s2.fileno(), n)
    try:
        k.connect(here)
    except BlockingIOError:
        pass
    t.join()
    s2.settimeout(5)
    print("accept", out, "for the other:", s2.accept()[1] == client.getsockname())
    os.close(n)
    os.close(dup)


accepted()


def pipe(name, call, make):
    r, w = os.pipe()
    r2, w2 = os.pipe()
    f = make(r)
    t, out = later(lambda: call(f))
    raw = getattr(f, "raw", f)
    raw.close()
    os.dup2(r2, r)
    os.write(w2, b"for another")
    os.close(w2)
    os.write(w, b"x")
    os.close(w)
    t.join()
    print(name, out, os.read(r2, 100))
    os.close(r)


pipe("FileIO.readall", lambda f: f.readall(), io.FileIO)
pipe("FileIO.read", lambda f: f.read(), io.FileIO)
pipe("BufferedReader.read", lambda f: f.read(), lambda fd: open(fd, "rb"))
