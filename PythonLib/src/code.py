"""Interactive interpreters in Python code."""
from _repl import interact as _interact


class InteractiveConsole:
    def __init__(self, locals=None, filename="<console>"):
        self.locals = {"__name__": "__console__", "__doc__": None} if locals is None else locals

    def raw_input(self, prompt=""):
        return input(prompt)

    def interact(self, banner=None, exitmsg=None):
        if banner:
            print(banner)
        _interact(self.locals, self.raw_input)
        if exitmsg:
            print(exitmsg)


def interact(banner=None, readfunc=None, local=None, exitmsg=None):
    c = InteractiveConsole(local)
    if readfunc:
        c.raw_input = readfunc
    c.interact(banner, exitmsg)
