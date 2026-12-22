"""Interactive session: what `python -i` and `python` on a terminal run."""
import sys


def _read(prompt):
    if "readline" in sys.modules and sys.stdin.isatty() and sys.stdout.isatty():
        try:
            return input(prompt) + "\n"
        except EOFError:
            return ""
    sys.stdout.flush()
    sys.stderr.write(str(prompt))
    sys.stderr.flush()
    return sys.stdin.readline()


def _show():
    t, e, tb = sys.exc_info()
    while tb is not None and tb.tb_frame.f_globals.get("__name__") in ("_repl", "codeop"):
        tb = tb.tb_next
    sys.last_exc = e
    sys.excepthook(t, e.with_traceback(tb), tb)


def main(banner=True):
    from codeop import CommandCompiler
    namespace = sys.modules["__main__"].__dict__
    if banner:
        sys.stderr.write(f'Python {sys.version} on {sys.platform}\nType "help", "copyright", "credits" or "license" for more information.\n')
    if not hasattr(sys, "ps1"):
        sys.ps1 = ">>> "
    if not hasattr(sys, "ps2"):
        sys.ps2 = "... "
    hook = getattr(sys, "__interactivehook__", None)
    if hook is not None and not sys.flags.isolated and sys.stdin.isatty():
        try:
            hook()
        except Exception:
            sys.stderr.write("Failed calling sys.__interactivehook__\n")
            _show()
    compiler = CommandCompiler()
    lines = []
    while True:
        try:
            line = _read(sys.ps2 if lines else sys.ps1)
            end = not line
            if line.endswith("\n"):
                line = line[:-1]
            if end and not lines:
                sys.stderr.write("\n")
                return
            lines.append(line)
            source = "\n".join(lines)
            if end:
                sys.stderr.write("\n")
                code = compile(source + "\n", "<stdin>", "single")
            else:
                code = compiler(source, "<stdin>", "single")
                if code is None:
                    continue
            lines = []
            exec(code, namespace)
        except SystemExit:
            raise
        except KeyboardInterrupt:
            lines = []
            sys.stderr.write("\nKeyboardInterrupt\n")
        except BaseException:
            lines = []
            _show()
