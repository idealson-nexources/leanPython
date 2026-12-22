"""Memory is reference counted by the host runtime: there is no collector to drive."""
_on = True


def enable():
    global _on
    _on = True


def disable():
    global _on
    _on = False


def isenabled():
    return _on


def collect(generation=2):
    return 0


def freeze():
    pass


unfreeze = freeze
get_threshold = lambda: (700, 10, 10)
set_threshold = lambda *a: None
get_count = lambda: (0, 0, 0)
garbage = []
