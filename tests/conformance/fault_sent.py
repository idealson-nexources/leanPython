# A signal of a fault that another process or the program itself sends ends the process; the second faulthandler.enable changes the file of the whole report.
import signal, subprocess, sys, tempfile

def end(status): return signal.Signals(-status).name if status < 0 else status
def run(code, *options):
    p = subprocess.run([sys.executable, *options, "-c", code], capture_output=True, text=True)
    return end(p.returncode), p.stdout, p.stderr.splitlines()[:1]

for name in "SIGSEGV", "SIGBUS", "SIGFPE", "SIGILL":
    n = f"signal.{name}"
    print(name, signal.getsignal(getattr(signal, name)) == signal.SIG_DFL)
    print(run(f"import os, signal, time; os.kill(os.getpid(), {n}); time.sleep(.2); print('alive')"))
    print(run(f"import signal; signal.raise_signal({n}); print('alive')"))
    print(run(f"import signal; signal.raise_signal({n}); print('alive')", "-X", "faulthandler"))
    print(run(f"import threading, signal, time; t = threading.Thread(target=signal.raise_signal, args=({n},)); t.start(); t.join(); time.sleep(.2); print('alive')"))
    print(run(f"import signal; signal.signal({n}, lambda *a: print(a[0])); signal.raise_signal({n}); print('alive'); signal.signal({n}, signal.SIG_DFL); signal.raise_signal({n})", "-u"))
    print(run(f"import signal; signal.signal({n}, signal.SIG_IGN); signal.raise_signal({n}); print('alive')"))
    p = subprocess.Popen([sys.executable, "-c", "print(1, flush=True); import time; time.sleep(20)"], stdout=subprocess.PIPE)
    p.stdout.readline()
    p.send_signal(getattr(signal, name))
    print(end(p.wait()))
    p.stdout.close()

for first in "faulthandler.enable()", "pass":
    with tempfile.NamedTemporaryFile("r") as f:
        print(run(f"import faulthandler, signal; {first}; faulthandler.enable(open({f.name!r}, 'w')); signal.raise_signal(signal.SIGABRT)"))
        print(f.read().splitlines()[0])

# what `signal` says of them, before and after
code = "import signal; print([signal.getsignal(getattr(signal, n)) for n in ('SIGSEGV', 'SIGBUS', 'SIGFPE', 'SIGILL', 'SIGABRT', 'SIGTERM')]); import faulthandler; faulthandler.enable(); print(signal.getsignal(11), signal.signal(11, signal.SIG_DFL), signal.getsignal(11))"
print(run(code)[1])
print(run(code, "-X", "faulthandler")[1])
