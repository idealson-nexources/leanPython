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
    try:
        return sys.stdin.readline()
    except OSError:
        # as the tokenizer, for which it is the end of the file
        return ""


def _show():
    t, e, tb = sys.exc_info()
    while tb is not None and tb.tb_frame.f_globals.get("__name__") in ("_repl", "codeop"):
        tb = tb.tb_next
    sys.last_exc = e
    sys.excepthook(t, e.with_traceback(tb), tb)


def _startup(path):
    """Run the file that PYTHONSTARTUP names, in `__main__`."""
    sys.audit("cpython.run_startup", path)
    try:
        with open(path, "rb") as f:
            source = f.read()
    except OSError:
        sys.stderr.write("Could not open PYTHONSTARTUP\n")
        raise
    names = sys.modules["__main__"].__dict__
    names["__file__"], names["__cached__"] = path, None
    try:
        exec(compile(source, path, "exec"), names)
    except Exception:
        _show()
    finally:
        names.pop("__file__", None)
        names.pop("__cached__", None)


def main(banner=True, first=False):
    """`first`: no program ran before."""
    from codeop import CommandCompiler
    namespace = sys.modules["__main__"].__dict__
    if banner:
        sys.stderr.write(f'Python {sys.version} on {sys.platform}\nType "help", "copyright", "credits" or "license" for more information.\n')
    if first and not sys.flags.ignore_environment:
        import os
        if path := os.environ.get("PYTHONSTARTUP"):
            _startup(path)
    hook = getattr(sys, "__interactivehook__", None)
    if hook is not None and not sys.flags.isolated and (sys.flags.interactive or sys.stdin.isatty()):
        sys.audit("cpython.run_interactivehook", hook)
        try:
            hook()
        except Exception:
            sys.stderr.write("Failed calling sys.__interactivehook__\n")
            _show()
    sys.audit("cpython.run_stdin")
    if not hasattr(sys, "ps1"):
        sys.ps1 = ">>> "
    if not hasattr(sys, "ps2"):
        sys.ps2 = "... "
    compiler = CommandCompiler()
    lines = []
    # MemoryErrors in a row: the session ends after 16, for there may be no way to run anything any more
    refused = 0
    while True:
        try:
            line = _read(sys.ps2 if lines else sys.ps1)
            end = not line
            if line.endswith("\n"):
                line = line[:-1]
            if end and not lines:
                # CPython finds the end by reading a statement, for which it needs memory
                compile("", "<stdin>", "exec")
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
            refused = 0
            exec(code, namespace)
        except SystemExit:
            raise
        except KeyboardInterrupt:
            lines = []
            sys.stderr.write("\nKeyboardInterrupt\n")
        except MemoryError:
            lines = []
            refused += 1
            if refused > 16:
                sys.exit(1)
            _show()
        except BaseException:
            lines = []
            refused = 0
            _show()
