# Several threads give the same bytes to calls that let other threads run. Lean counts who refers to an object without any lock: a thread that counted
# while another one does would leave a wrong count, and the bytes would be freed too early, or never (docs/runtime.md). CPython prints the same, of course.
import ctypes, hashlib, os, socket, sqlite3, ssl, threading, time

def count(b):
    "References to the contents, from the header of the object of Lean; 0 with CPython."
    head = ctypes.c_uint64.from_address(id(b)).value
    return head & 0xffffffff if head >> 56 == 0xf8 else 0

def check(name, work, n=4, seconds=0.8, size=64):
    data = bytes(i % 251 for i in range(size))
    before, stop, errors = count(data), time.monotonic() + seconds, []
    def run(k):
        try: work(data, stop, k)
        except BaseException as e: errors.append(e)
    ts = [threading.Thread(target=run, args=(k,)) for k in range(n)]
    for t in ts: t.start()
    for t in ts: t.join()
    after = count(data)
    print(name, errors or "ok", "" if before == after else f"count {before}, then {after}")

def hash_(data, stop, k):
    while time.monotonic() < stop:
        for _ in range(100): hashlib.pbkdf2_hmac("sha256", data, data, 5)
check("hashlib", hash_, seconds=2)

def write(data, stop, k):
    r, w = os.pipe()
    while time.monotonic() < stop:
        for _ in range(100):
            os.write(w, data)
            assert os.read(r, 100) == data
    os.close(r); os.close(w)
check("os.write", write)

def send(data, stop, k):
    a, b = socket.socketpair()
    with a, b:
        while time.monotonic() < stop:
            for _ in range(100):
                a.sendall(data)
                assert b.recv(100) == data
check("socket.sendall", send)

def sql(data, stop, k):
    with sqlite3.connect(":memory:") as c:
        c.execute("create table t (x)")
        while time.monotonic() < stop:
            for _ in range(20):
                c.execute("insert into t values (?)", (data,))
                assert c.execute("select x from t where x = ?", (data,)).fetchone() == (data,)
            c.executescript("delete from t; select 1; select 2;")
    c.close()
check("sqlite3", sql)

def tls(data, stop, k):
    def context(side):
        c = ssl.SSLContext(side)
        c.check_hostname = False
        c.verify_mode = ssl.CERT_NONE
        c.maximum_version = ssl.TLSVersion.TLSv1_2
        c.set_ciphers("AECDH-AES128-SHA:@SECLEVEL=0")
        return c
    a, b = socket.socketpair()
    t = threading.Thread(target=lambda: serve.append(context(ssl.PROTOCOL_TLS_SERVER).wrap_socket(b, server_side=True)))
    serve = []
    t.start()
    a = context(ssl.PROTOCOL_TLS_CLIENT).wrap_socket(a)
    t.join()
    b, = serve
    with a, b:
        while time.monotonic() < stop:
            for _ in range(20):
                a.sendall(data)
                assert b.recv(100) == data
check("ssl", tls)

libc = ctypes.CDLL(None)
def foreign(data, stop, k):
    own = ctypes.create_string_buffer(data)
    while time.monotonic() < stop:
        for _ in range(100):
            assert libc.memcmp(data, own, len(data)) == 0
check("ctypes", foreign)

# functions of Python called by C: by the threads that gave the turn for that call, and by threads that C started
compare = ctypes.CFUNCTYPE(ctypes.c_int, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int))(lambda a, b: a[0] - b[0])
def sort(data, stop, k):
    while time.monotonic() < stop:
        numbers = (ctypes.c_int * 20)(*range(20, 0, -1))
        libc.qsort(numbers, 20, 4, compare)
        assert list(numbers) == list(range(1, 21))
check("callbacks", sort)

calls = []
begin = ctypes.CFUNCTYPE(ctypes.c_void_p, ctypes.c_void_p)(lambda x: calls.append(x))
libc.pthread_join.argtypes = [ctypes.c_ulong, ctypes.c_void_p]
def start(data, stop, k):
    for _ in range(50):
        ts = [ctypes.c_ulong() for _ in range(4)]
        for i, t in enumerate(ts): assert libc.pthread_create(ctypes.byref(t), None, begin, i + 1) == 0
        for t in ts: assert libc.pthread_join(t.value, None) == 0
check("threads of C", start)
print(len(calls), sum(calls))
