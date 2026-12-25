# At the exit, CPython does not destroy what a daemon thread still holds: only "end" is printed.
import threading, time
class R:
    def __del__(self): print("del")
r = R()
def f(x):
    while True: time.sleep(.01)
threading.Thread(target=f, args=(R(),), daemon=True).start(); time.sleep(.1); print("end")
