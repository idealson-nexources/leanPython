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


class _Typed:
    """Compile lines typed at a prompt as CPython does, which asks for one more only where its parser needs it: the first error is told at once."""

    def __init__(self, flags):
        import __future__
        self.flags = flags
        self.features = [getattr(__future__, name) for name in __future__.all_feature_names]

    def __call__(self, lines, file, end):
        """The code, or None if more lines may come; `end`: there are no more."""
        from _embed import compile_typed
        source = "".join(lines)
        try:
            # PyCF_ALLOW_INCOMPLETE_INPUT
            code = compile_typed(source, file, "single", self.flags | (0 if end else 0x4000), True)
        except SyntaxError as e:
            if not end and e.msg == "incomplete input":
                return None
            raise
        for feature in self.features:
            self.flags |= code.co_flags & feature.compiler_flag
        return code


def one(read, file, encoding, flags):
    """`PyRun_InteractiveOne`: the code of the next statement, None at the end of the file, or the exception. `read` gives a line, as bytes, after a prompt."""
    def prompt(name):
        try:
            return str(getattr(sys, name, ""))
        except Exception:
            return ""

    compiler = _Typed(flags)
    first, then = prompt("ps1"), prompt("ps2")
    lines = []
    try:
        while True:
            line = read(then if lines else first)
            if line:
                lines.append(line)
            end = not line.endswith(b"\n")
            if end:
                # a line that is not finished needs the next one too
                if line:
                    read(then)
                sys.stderr.write("\n")
                if not lines or lines[0].lstrip().startswith(b"#"):
                    return None
            try:
                texts = [line.decode(encoding) for line in lines]
            except UnicodeDecodeError:
                texts = None
            if texts is None:
                # as the bytes of a file: the parser says where
                return compile(b"".join(lines), file, "single", flags, True)
            code = compiler(texts, file, end)
            if code is not None:
                return code
    except BaseException as e:
        return e.with_traceback(None)


def main(banner=True, first=False):
    """`first`: no program ran before."""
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
    compiler = _Typed(0)
    lines = []
    # MemoryErrors in a row: the session ends after 16, for there may be no way to run anything any more
    refused = 0
    while True:
        try:
            line = _read(sys.ps2 if lines else sys.ps1)
            end = not line.endswith("\n")
            if line:
                lines.append(line)
                if end:
                    # a line that is not finished needs the next one too
                    _read(sys.ps2)
            elif not lines:
                # CPython finds the end by reading a statement, for which it needs memory
                compile("", "<stdin>", "exec")
            if end:
                sys.stderr.write("\n")
                if not lines or lines[0].lstrip().startswith("#"):
                    return
            code = compiler(lines, "<stdin>", end)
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
