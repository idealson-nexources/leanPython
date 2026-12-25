# The class of OSError that each number gives: the numbers are those of the system.
import errno

classes = {"EAGAIN EALREADY EINPROGRESS EWOULDBLOCK": BlockingIOError, "EPIPE ESHUTDOWN": BrokenPipeError, "ECHILD": ChildProcessError,
           "ECONNABORTED": ConnectionAbortedError, "ECONNREFUSED": ConnectionRefusedError, "ECONNRESET": ConnectionResetError, "EEXIST": FileExistsError,
           "ENOENT": FileNotFoundError, "EISDIR": IsADirectoryError, "ENOTDIR": NotADirectoryError, "EINTR": InterruptedError,
           "EACCES EPERM ENOTCAPABLE": PermissionError, "ESRCH": ProcessLookupError, "ETIMEDOUT": TimeoutError}
want = {getattr(errno, n): c for names, c in classes.items() for n in names.split() if hasattr(errno, n)}
print([(n, errno.errorcode.get(n), type(OSError(n, "x")).__name__) for n in range(-5, 200) if type(OSError(n, "x")) is not want.get(n, OSError)])
