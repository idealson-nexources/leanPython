"""Child processes (run to completion)."""
import _os
import os

PIPE, STDOUT, DEVNULL = -1, -2, -3


class SubprocessError(Exception):
    pass


class CalledProcessError(SubprocessError):
    def __init__(self, returncode, cmd, output=None, stderr=None):
        self.returncode, self.cmd, self.output, self.stderr = returncode, cmd, output, stderr
    stdout = property(lambda s: s.output)

    def __str__(self):
        return f"Command '{self.cmd}' returned non-zero exit status {self.returncode}."


class TimeoutExpired(SubprocessError):
    def __init__(self, cmd, timeout, output=None, stderr=None):
        self.cmd, self.timeout, self.output, self.stderr = cmd, timeout, output, stderr


class CompletedProcess:
    def __init__(self, args, returncode, stdout=None, stderr=None):
        self.args, self.returncode, self.stdout, self.stderr = args, returncode, stdout, stderr

    def check_returncode(self):
        if self.returncode:
            raise CalledProcessError(self.returncode, self.args, self.stdout, self.stderr)

    def __repr__(self):
        a = [f"args={self.args!r}", f"returncode={self.returncode!r}"]
        a += [f"{n}={getattr(self, n)!r}" for n in ("stdout", "stderr") if getattr(self, n) is not None]
        return f"CompletedProcess({', '.join(a)})"


def run(args, *, input=None, capture_output=False, timeout=None, check=False, stdout=None, stderr=None, text=None, universal_newlines=None,
        encoding=None, shell=False, cwd=None, env=None, **kw):
    import sys
    argv = ["/bin/sh", "-c", args] if shell else [args] if isinstance(args, str) else [os.fspath(a) for a in args]
    if env is not None:
        argv = ["env", "-i"] + [f"{k}={v}" for k, v in env.items()] + argv
    if capture_output:
        stdout = stderr = PIPE
    text = text or universal_newlines or encoding
    if isinstance(input, bytes):
        input = input.decode()
    sys.stdout.flush()
    code, out, err = _os.run(argv, os.fspath(cwd) if cwd is not None else None, input)
    if stderr == STDOUT:
        out, err = out + err, ""
    if stdout is None:
        sys.stdout.write(out)
        out = None
    if stderr is None:
        sys.stderr.write(err)
        err = None
    conv = lambda s, f: None if s is None or f in (DEVNULL, STDOUT) else s if text else s.encode()
    r = CompletedProcess(args, code, conv(out, stdout), conv(err, stderr))
    if check:
        r.check_returncode()
    return r


def check_output(args, **kw):
    return run(args, stdout=PIPE, check=True, **kw).stdout


def check_call(args, **kw):
    run(args, check=True, **kw)
    return 0


def call(args, **kw):
    return run(args, **kw).returncode


def getoutput(cmd):
    return run(cmd, shell=True, stdout=PIPE, stderr=STDOUT, text=True).stdout.rstrip("\n")


class Popen:
    def __init__(self, args, *, stdin=None, stdout=None, stderr=None, **kw):
        self.args, self._kw = args, dict(stdout=stdout, stderr=stderr, **kw)
        self.returncode = None
        self.pid = 0

    def communicate(self, input=None, timeout=None):
        r = run(self.args, input=input, **self._kw)
        self.returncode = r.returncode
        return r.stdout, r.stderr

    def wait(self, timeout=None):
        if self.returncode is None:
            self.communicate()
        return self.returncode

    def poll(self):
        return self.returncode

    def terminate(self):
        pass
    kill = terminate

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.wait()
