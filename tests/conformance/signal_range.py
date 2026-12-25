# The numbers of signals end where those of the system do.
import _thread
import signal

for n in 0, -1, signal.NSIG, signal.NSIG + 1:
    for f in _thread.interrupt_main, signal.getsignal, signal.strsignal:
        try:
            print(f.__name__, f(n))
        except ValueError as e:
            print(f.__name__, "ValueError", e)
signal.signal(signal.SIGUSR1, lambda n, f: print("answered", n == signal.SIGUSR1))
_thread.interrupt_main(signal.SIGUSR1)
