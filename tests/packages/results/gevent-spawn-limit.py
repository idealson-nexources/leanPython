# gevent 26.9.0: more than 10,000 greenlets, one after the other. CPython: "ok". Here: RecursionError in the hub at the 9998th, then LoopExit.
import gevent
n = 0
try:
    while n < 20000: gevent.spawn(lambda: 1).get(); n += 1
    print("ok")
except BaseException as e: print("stopped after", n, type(e).__name__)
