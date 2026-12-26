# The DeprecationWarning of os.fork() and os.forkpty() in a process that has other threads: when it comes, what counts as a thread, and what becomes of an
# exception made of it: the child is there already, so the exception is dropped and the pid returned.
import faulthandler
import os
import subprocess
import threading
import time
import warnings
import _xxsubinterpreters as interpreters
import sys
sys.stdout.reconfigure(line_buffering=True)  # in order with what is written to the standard error


def fork(how=os.fork):
    r = how()
    pid = r if how is os.fork else r[0]
    if pid == 0:
        os._exit(0)
    status = os.waitpid(pid, 0)[1]
    if how is not os.fork:
        os.close(r[1])
    return os.waitstatus_to_exitcode(status)


def text(w):
    return str(w.message).replace(f"pid={os.getpid()}", "pid=PID")


def tries(when):
    for action in "always", "error":
        for how in os.fork, os.forkpty:
            with warnings.catch_warnings(record=True) as seen:
                warnings.simplefilter(action)
                try:
                    r = fork(how)
                except Exception as e:
                    r = f"{type(e).__name__}: {e}"
            print(f"{when}, {action}, {how.__name__}: {r}", [(w.category.__name__, text(w)) for w in seen])


stop = threading.Event()
tries("alone")
t = threading.Thread(target=stop.wait, daemon=True)
t.start()
tries("a thread")

# its place among the hooks, the import lock, and a function that fails
import _imp
note = []
os.register_at_fork(before=lambda: note.append("before"), after_in_parent=lambda: note.append(f"after in parent, import lock {_imp.lock_held()}"))
with warnings.catch_warnings():
    warnings.simplefilter("always")

    def show(message, category, *rest):
        note.append(f"warning, import lock {_imp.lock_held()}")
        raise KeyError("lost")

    warnings.showwarning = show
    print("hooks:", fork(), note)

# the child has one thread
with warnings.catch_warnings():
    warnings.simplefilter("ignore")
    r, w = os.pipe()
    pid = os.fork()
    if pid == 0:
        with warnings.catch_warnings(record=True) as seen:
            warnings.simplefilter("always")
            fork()
        os.write(w, f"{len(seen)} warnings".encode())
        os._exit(0)
    os.waitpid(pid, 0)
    print("in the child:", os.read(r, 100).decode())

# subprocess makes a process without a word
with warnings.catch_warnings(record=True) as seen:
    warnings.simplefilter("always")
    print("subprocess:", subprocess.call(["true"]), subprocess.call(["true"], preexec_fn=lambda: None), len(seen))

stop.set()
t.join()
time.sleep(0.2)
tries("the thread has ended")

# threads that `threading` does not know
faulthandler.dump_traceback_later(600)
tries("dump_traceback_later")
faulthandler.cancel_dump_traceback_later()
time.sleep(0.2)
tries("cancelled")

for isolated, name in (False, "forkpty"), (True, "forkpty"), (True, "fork"):
    i = interpreters.create(isolated=isolated)
    interpreters.run_string(i, f"import os\ntry: os.{name}()\nexcept RuntimeError as e: print('isolated {isolated}, {name}:', e, flush=True)")
    interpreters.destroy(i)
