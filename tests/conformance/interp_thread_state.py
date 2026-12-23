# what belongs to a thread belongs to it in one interpreter: `PyThreadState`, not the thread of the system
import _thread
import _xxsubinterpreters as interps
import asyncio
import contextvars
import ctypes
import faulthandler
import os
import sys
import threading

faulthandler.dump_traceback_later(50, exit=True)
r, w = os.pipe()


def told():
    return os.read(r, 5000).decode()


def run(i, code, **kw):
    interps.run_string(i, code, dict(w=w, **kw))


# the end of a thread is told, whatever the interpreters that it made have imported
def work(code):
    i = interps.create()
    run(i, code)
    interps.destroy(i)


for code in ["import threading", "import logging", "import concurrent.futures", "import asyncio, warnings",
             "import threading\nt = threading.Thread(target=int)\nt.start()\nt.join()"]:
    t = threading.Thread(target=work, args=(code,))
    t.start()
    t.join(20)
    print(code.split("\n")[0], t.is_alive())

# the values of the thread
var = contextvars.ContextVar("var")
var.set(5)
inner = """
import _thread, contextvars, os, sys
def values():
    return (sys.getprofile(), sys.gettrace(), sys.get_asyncgen_hooks(), sys.get_coroutine_origin_tracking_depth(), sys.exc_info(),
            len(contextvars.copy_context()), _thread._count(), _thread.stack_size())
os.write(w, repr(values()).encode() + b"\\n")
sys.set_coroutine_origin_tracking_depth(9)
sys.set_asyncgen_hooks(finalizer=len)
contextvars.ContextVar("var").set(1)
_thread.stack_size(1 << 20)
"""


def values():
    hooks = sys.get_asyncgen_hooks()
    return (sys.getprofile() is not None, sys.gettrace(), hooks.firstiter, hooks.finalizer, sys.get_coroutine_origin_tracking_depth(),
            var.get(None), len(contextvars.copy_context()), ctypes.get_errno(), getattr(local, "x", None))


local = threading.local()


def work():
    print(values())
    sys.setprofile(lambda *a: None)
    sys.set_asyncgen_hooks(firstiter=print)
    sys.set_coroutine_origin_tracking_depth(3)
    ctypes.set_errno(33)
    var.set(7)
    local.x = 1
    i = interps.create()
    run(i, inner)
    try:
        raise KeyError
    except KeyError:
        run(i, "os.write(w, repr(values()).encode())")
        print(sys.exc_info()[0])
    seen = values()
    sys.setprofile(None)
    interps.destroy(i)
    print(seen)


_thread.stack_size(1 << 19)
t = threading.Thread(target=work)
t.start()
t.join(20)
print(told())
print(values(), _thread.stack_size(0))


# two threads of one interpreter: each has its own
def other(ready, go):
    sys.set_asyncgen_hooks(firstiter=print)
    sys.set_coroutine_origin_tracking_depth(2)
    ready.set()
    go.wait(20)
    print(sys.get_asyncgen_hooks().firstiter, sys.get_coroutine_origin_tracking_depth())


ready, go = threading.Event(), threading.Event()
t = threading.Thread(target=other, args=(ready, go))
t.start()
ready.wait(20)
print(sys.get_asyncgen_hooks(), sys.get_coroutine_origin_tracking_depth())
sys.set_asyncgen_hooks(firstiter=len)
sys.set_coroutine_origin_tracking_depth(1)
go.set()
t.join(20)
print(sys.get_asyncgen_hooks().firstiter, sys.get_coroutine_origin_tracking_depth())
sys.set_asyncgen_hooks(None, None)
sys.set_coroutine_origin_tracking_depth(0)


# a loop runs in one interpreter; another one may run its own meanwhile
async def outer():
    i = interps.create()
    run(i, """if 1:
        import asyncio, os, warnings
        async def main():
            await asyncio.sleep(0)
            return asyncio.get_running_loop() is not None
        try:
            asyncio.get_running_loop()
        except RuntimeError as e:
            os.write(w, str(e).encode() + b" ")
        os.write(w, repr(asyncio.run(main())).encode())""")
    interps.destroy(i)
    print(told())
    await asyncio.sleep(0)
    return asyncio.get_running_loop() is loop


loop = asyncio.new_event_loop()
print(loop.run_until_complete(outer()))
loop.close()


# a trace set for all threads is for those of the interpreter
def waits(ready, go):
    ready.set()
    go.wait(20)
    print(sys.getprofile())


ready, go = threading.Event(), threading.Event()
t = threading.Thread(target=waits, args=(ready, go))
t.start()
ready.wait(20)
i = interps.create()
run(i, "import threading\nthreading.setprofile_all_threads(lambda *a: None)\nthreading.setprofile_all_threads(None)")
run(i, "threading.settrace_all_threads(lambda *a: None)")
print(sys.gettrace(), sys.getprofile())
interps.destroy(i)
go.set()
t.join(20)

print(type(sys.get_asyncgen_hooks()), sys.get_asyncgen_hooks())
faulthandler.cancel_dump_traceback_later()
