# A lock that is released while a thread waits for it is free, for who asks, until that thread runs
import _thread, re, sys, threading, time

sys.setswitchinterval(5)  # nobody else runs between two lines

def waiting(lock, done):
    ready = threading.Event()
    def run():
        ready.set()
        with lock: done.append("taken")
    t = threading.Thread(target=run)
    t.start(); ready.wait(); time.sleep(0.05)
    return t

def text(lock): return re.sub(" at 0x.*", "", repr(lock))

for _ in range(3):
    lock, done = _thread.allocate_lock(), []
    lock.acquire()
    t = waiting(lock, done)
    print(lock.locked(), text(lock), end=" | ")
    lock.release(); a = lock.locked(); b = text(lock); c = list(done)
    t.join()
    print(a, b, c, done, lock.locked())

lock, done = _thread.allocate_lock(), []
lock.acquire()
t = waiting(lock, done)
lock.release()
try: lock.release(); print("released twice")
except RuntimeError as e: print(e)
t.join(); print(done, lock.locked(), lock.acquire(False))

lock, done = threading.RLock(), []
lock.acquire()
t = waiting(lock, done)
lock.release(); a = lock._is_owned(); b = text(lock)
t.join(); print(a, b, done, text(lock))

# a program whose threads wait for the end of the main one
import subprocess
P = '''if 1:
    import sys, threading, time
    def f(m): m.join(); time.sleep(0.01); sys.stdout.write("end of thread\\n")
    for _ in range(3): threading.Thread(target=f, args=(threading.current_thread(),)).start()
    time.sleep(0.02)
    print("end of main", flush=True)
'''
print({(r.returncode, *sorted(r.stdout.split("\n")), r.stderr) for r in [subprocess.run([sys.executable, "-c", P], capture_output=True, text=True) for _ in range(12)]})
