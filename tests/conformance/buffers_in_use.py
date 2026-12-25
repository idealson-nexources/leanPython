# While a call looks at a buffer, its owner keeps its size: whoever wants to change it gets a BufferError, another thread or the code that the call runs.
import codecs
import io
import os
import re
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


def change(b):
    out = []
    for f in lambda: b.append(1), lambda: b.__delitem__(0), b.clear:
        try:
            f()
            out.append("done")
        except BufferError:
            out.append("BufferError")
    return out


def meanwhile(name, b, call, go):
    out, tid = [], []

    def run():
        tid.append(threading.get_native_id())
        try:
            out.append(call(b))
        except Exception as e:
            out.append(f"{type(e).__name__}: {e}")
    t = threading.Thread(target=run)
    t.start()
    while not tid or not waits(tid[0]):
        time.sleep(0.01)
    during = change(b)
    go()
    t.join()
    print(name, during, out, len(b), b[:4], change(b))


def reading(name, call):
    r, w = os.pipe()
    meanwhile(name, bytearray(8), lambda b: call(r, b), lambda: os.write(w, b"abc"))
    os.close(w)
    os.close(r)


reading("os.readv", lambda fd, b: os.readv(fd, [b]))
reading("os.readv 2", lambda fd, b: os.readv(fd, [bytearray(2), b]))
reading("FileIO.readinto", lambda fd, b: io.FileIO(fd, closefd=False).readinto(b))
reading("BufferedReader.readinto1", lambda fd, b: open(fd, "rb", closefd=False).readinto1(b))


def writing(name, call):
    r, w = os.pipe()
    size = 300000

    def drain():
        n = 0
        while n < size:
            n += len(os.read(r, 65536))
    meanwhile(name, bytearray(b"q" * size), lambda b: call(w, b), drain)
    os.close(w)
    os.close(r)


writing("os.write", os.write)
writing("os.writev", lambda fd, b: os.writev(fd, [b]))
writing("FileIO.write", lambda fd, b: io.FileIO(fd, "w", closefd=False).write(b))
writing("BufferedWriter.write", lambda fd, b: open(fd, "wb", closefd=False).write(b))


def receiving(name, call):
    a, b = socket.socketpair()
    meanwhile(name, bytearray(8), lambda x: call(a, x), lambda: b.send(b"abc"))


receiving("recv_into", lambda s, b: s.recv_into(b))
receiving("recvfrom_into", lambda s, b: s.recvfrom_into(b)[0])
receiving("recvmsg_into", lambda s, b: s.recvmsg_into([bytearray(1), b])[0])


def sending(name, call):
    a, b = socket.socketpair()
    size = 1000000

    def drain():
        n = 0
        while n < size:
            n += len(b.recv(65536))
    meanwhile(name, bytearray(b"q" * size), lambda x: call(a, x), drain)


sending("sendall", lambda s, b: s.sendall(b))
sending("send", lambda s, b: s.send(b))
sending("sendmsg", lambda s, b: s.sendmsg([b]))


# the code that a call runs
def replaced(m):
    seen.append(change(b))
    return b"-"


for call in (lambda: re.sub(rb"X", replaced, b), lambda: re.compile(rb"(X)|b").subn(replaced, b, 2)):
    seen = []
    b = bytearray(b"aXbXc")
    print(call(), seen, b, change(b))
b = bytearray(b"aXbXc")
it = re.finditer(rb"X", b)
print(next(it).span(), change(b), [m.span() for m in it])
del it
b = bytearray(b"aXbXc")
s = re.compile(rb"\w").scanner(b)
print(s.match().span(), change(b), s.match().span())
del s
print(change(b))


def handler(e):
    seen.append(change(b))
    return "?", e.end


codecs.register_error("changes", handler)
for name in "utf-8", "ascii", "utf-16-le", "utf-7", "unicode_escape", "cp1252", "shift_jis":
    data = {"utf-16-le": b"a\x00\x00\xdcb\x00", "utf-7": b"a+\xffb", "unicode_escape": b"a\\xzb", "cp1252": b"a\x81b", "shift_jis": b"a\xffb"}.get(name, b"a\xffb")
    for call in lambda: b.decode(name, "changes"), lambda: str(b, name, "changes"), lambda: codecs.decode(b, name, "changes"):
        seen = []
        b = bytearray(data)
        print(name, ascii(call()), seen, b, change(b))
