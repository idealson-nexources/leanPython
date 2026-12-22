"""Interactive session."""
import sys


def _run(src, ns):
    """Execute one input; False when more lines are needed."""
    try:
        code = compile(src, "<stdin>", "single")
    except SyntaxError as e:
        if not src.endswith("\n\n") and _incomplete(src, e):
            return False
        raise
    exec(code, ns)
    return True


def _incomplete(src, e):
    m = str(e.msg)
    return ("never closed" in m or "expected an indented block" in m or "unterminated triple-quoted" in m or "EOF" in m
            or e.lineno is not None and e.lineno > src.count("\n"))


def _compound(src):
    first = src.lstrip().split("\n", 1)[0]
    return first.startswith("@") or first.split("#")[0].rstrip().endswith(":")


def interact(ns=None, ask=input):
    ns = {"__name__": "__main__", "__builtins__": __builtins__} if ns is None else ns
    sys.ps1, sys.ps2 = getattr(sys, "ps1", ">>> "), getattr(sys, "ps2", "... ")
    buf = ""
    while True:
        try:
            line = ask(sys.ps2 if buf else sys.ps1)
        except EOFError:
            print()
            return
        buf += line + "\n"
        if not buf.strip():
            buf = ""
            continue
        # a block ends with an empty line
        if _compound(buf) and line.strip():
            continue
        try:
            if _run(buf, ns):
                buf = ""
        except SystemExit:
            raise
        except BaseException:
            import traceback
            t, e, tb = sys.exc_info()
            while tb is not None and tb.tb_frame.f_code.co_filename != "<stdin>":
                tb = tb.tb_next
            traceback.print_exception(t, e, tb)
            buf = ""


if __name__ == "__main__":
    print(f"LeanPython {sys.version.split()[0]} on {sys.platform}\nUse exit() or Ctrl-D to leave.")
    interact({"__name__": "__main__", "__doc__": None})
