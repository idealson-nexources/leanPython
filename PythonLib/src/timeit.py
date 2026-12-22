import time

default_timer = time.perf_counter
default_number = 1000000
default_repeat = 5


class Timer:
    def __init__(self, stmt="pass", setup="pass", timer=default_timer, globals=None):
        self.timer, self._g = timer, {} if globals is None else globals
        self._s, self._r = self._fn(setup), self._fn(stmt)

    def _fn(self, s):
        if callable(s):
            return s
        code = compile(s, "<timeit-src>", "exec")
        return lambda: exec(code, self._g)

    def timeit(self, number=default_number):
        self._s()
        f, t = self._r, self.timer
        a = t()
        for _ in range(number):
            f()
        return t() - a

    def repeat(self, repeat=default_repeat, number=default_number):
        return [self.timeit(number) for _ in range(repeat)]

    def autorange(self, callback=None):
        i = 1
        while True:
            for j in 1, 2, 5:
                t = self.timeit(i * j)
                if callback:
                    callback(i * j, t)
                if t >= 0.2:
                    return i * j, t
            i *= 10


def timeit(stmt="pass", setup="pass", timer=default_timer, number=default_number, globals=None):
    return Timer(stmt, setup, timer, globals).timeit(number)


def repeat(stmt="pass", setup="pass", timer=default_timer, repeat=default_repeat, number=default_number, globals=None):
    return Timer(stmt, setup, timer, globals).repeat(repeat, number)
