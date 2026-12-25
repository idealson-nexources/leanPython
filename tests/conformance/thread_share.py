# A thread that takes the turn again after a wait has it for `sys.getswitchinterval()` before another one gets it
import threading, time

class Thing:
    def __del__(self): pass

def rounds(n):
    lock = threading.Lock()
    lock.acquire()
    done = [False] * n
    def work():
        for i in range(n):
            time.sleep(0.006)
            # on a loaded machine the other thread may not have taken it yet
            while not lock.locked(): time.sleep(0.001)
            lock.release()
            # the other thread waits for the turn; what ends here is not a reason to give it
            for j in range(20): Thing()
            done[i] = True
    t = threading.Thread(target=work)
    t.start()
    late = 0
    for i in range(n):
        lock.acquire()
        if not done[i]: late += 1
    t.join()
    return late

late = rounds(100)
print('late', late if late > 10 else 'at most 10')
