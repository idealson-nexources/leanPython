"""What a program sees on a system without the libraries that some modules need. Run by tests/libraries.sh, which hides them."""
import sys

NEED = ["_crypt", "_ctypes", "_curses", "_curses_panel", "_dbm", "_gdbm", "_sqlite3", "_ssl", "_tkinter", "_uuid", "readline"]
ABOVE = ["crypt", "ctypes", "ctypes.util", "curses", "curses.panel", "dbm.gnu", "dbm.ndbm", "sqlite3", "ssl", "tkinter", "tkinter.ttk", "turtle"]


def attempt(what, *args):
    try:
        print(what if isinstance(what, str) else what.__name__, "->", __import__(what) and "imported" if isinstance(what, str) else what(*args))
    except Exception as e:
        print(what if isinstance(what, str) else what.__name__, "->", type(e).__name__ + ":", e, getattr(e, "name", None))


print("--- before importlib is loaded, then after")
for turn in range(2):
    for name in NEED + ABOVE:
        attempt(name)
    if not turn:
        import importlib.util
        import pkgutil

print("--- nothing lists them")
listed = {m.name for m in pkgutil.iter_modules()}
for name in NEED:
    print(name, importlib.util.find_spec(name), name in sys.builtin_module_names, name in listed, name in sys.modules)
print({"os", "json", "sqlite3", "tkinter", "curses"} <= listed)

print("--- what does without")
import uuid
print(uuid.uuid1().version, uuid.uuid4().version, uuid.uuid5(uuid.NAMESPACE_DNS, "python.org"), uuid._generate_time_safe, uuid._UuidCreate)
import hashlib
print(sorted(hashlib.algorithms_guaranteed), hashlib.sha256(b"abc").hexdigest()[:16], hashlib.new("sha3_256", b"abc").hexdigest()[:16])
import dbm
import os
import tempfile
with tempfile.TemporaryDirectory() as d:
    with dbm.open(d + "/x", "c") as db:
        db["a"] = "b"
        print(type(db).__module__, dict(db))
    print(dbm.whichdb(d + "/x"), sorted(os.listdir(d)))
    import shelve
    with shelve.open(d + "/y") as s:
        s["k"] = [1, 2]
        print(dict(s))
import cmd
import code
import io
import pdb
import rlcompleter
c = rlcompleter.Completer({"value_one": 1, "value_two": 2})
print(c.complete("value_", 0), c.complete("value_", 1), c.complete("value_", 2))


def session(run, text):
    old = sys.stdin
    sys.stdin = io.StringIO(text)
    try:
        run()
    finally:
        sys.stdin = old


def debug():
    x = 41
    pdb.Pdb(stdout=shown, nosigint=True, readrc=False).set_trace()
    x += 1
    return x


shown = io.StringIO()
session(debug, "p x\nn\np x\nc\n")
print(shown.getvalue().replace(os.path.dirname(os.path.abspath(__file__)), ""))
stderr, sys.stderr = sys.stderr, sys.stdout
session(lambda: code.interact("hello", local={}, exitmsg="bye"), "a = 6\nprint(a * 7)\n")
sys.stderr = stderr
class Shell(cmd.Cmd):
    def do_say(self, line): print("said", line)
    def do_end(self, line): return True
session(Shell().cmdloop, "say one\nend\n")
print()

print("--- the network without TLS")
import asyncio
import ftplib
import http.client
import imaplib
import poplib
import smtplib
import threading
import urllib.request
from http.server import BaseHTTPRequestHandler, HTTPServer
print([hasattr(m, n) for m, n in ((http.client, "HTTPSConnection"), (urllib.request, "HTTPSHandler"), (ftplib, "FTP_TLS"), (imaplib, "IMAP4_SSL"),
                                  (poplib, "POP3_SSL"), (smtplib, "SMTP_SSL"))])


class Handler(BaseHTTPRequestHandler):
    def do_GET(self):
        self.send_response(200)
        self.end_headers()
        self.wfile.write(b"plain " + self.path.encode())

    def log_message(self, *args):
        pass


server = HTTPServer(("127.0.0.1", 0), Handler)
threading.Thread(target=server.serve_forever, daemon=True).start()
opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
print(opener.open(f"http://127.0.0.1:{server.server_port}/page").read())
for f in (lambda: opener.open("https://127.0.0.1/"), lambda: http.client.HTTPSConnection("x"), lambda: smtplib.SMTP_SSL("x")):
    attempt(f)
server.shutdown()
server.server_close()


async def talk():
    async def answer(reader, writer):
        writer.write((await reader.readline()).upper())
        writer.close()
    server = await asyncio.start_server(answer, "127.0.0.1", 0)
    reader, writer = await asyncio.open_connection(*server.sockets[0].getsockname())
    writer.write(b"hello\n")
    print(await reader.read())
    writer.close()
    server.close()
    child = await asyncio.create_subprocess_exec(sys.executable, "-c", "print(6 * 7)", stdout=asyncio.subprocess.PIPE)
    print(await child.communicate())
    try:
        await asyncio.open_connection("127.0.0.1", 1, ssl=True)
    except Exception as e:
        print(type(e).__name__, e)


asyncio.run(talk())

print("--- processes")
import multiprocessing
context = multiprocessing.get_context("fork")
sys.stdout.flush()
with context.Pool(2) as pool:
    print(pool.map(abs, [-1, 2, -3]))
queue = context.SimpleQueue()
child = context.Process(target=queue.put, args=("from the child",))
child.start()
print(queue.get())
child.join()
attempt(lambda: context.Value("i", 1))
from concurrent.futures import ProcessPoolExecutor
with ProcessPoolExecutor(1, mp_context=context) as pool:
    print(pool.submit(pow, 2, 10).result())

print("--- help")
import contextlib
import pydoc
import subprocess
out = io.StringIO()
with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out):
    pydoc.apropos("secure sockets")
    pydoc.apropos("sqlite")
print([line for line in out.getvalue().splitlines() if line.startswith(("_ssl", "ssl", "_sqlite3", "sqlite3 ", "Traceback"))])
for name in "ssl", "_ssl", "json":
    r = subprocess.run([sys.executable, "-m", "pydoc", name], capture_output=True, text=True)
    print(r.returncode, r.stdout.splitlines()[0], r.stderr)
