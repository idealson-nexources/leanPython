# Every constant (a number, or a text or bytes) and every name of the modules whose constants come from the system.
import sys
for m in "os posix socket _socket select signal _signal resource termios errno mmap fcntl time stat _stat syslog math sys".split():
    try: M = __import__(m)
    except ImportError as e: print(m, "ImportError", e); continue
    for n in sorted(dir(M)):
        v = getattr(M, n)
        if m == "sys" and n not in ("maxsize", "byteorder", "platform", "platlibdir", "abiflags", "hexversion", "maxunicode", "float_info", "int_info", "hash_info", "thread_info"): continue
        if m == "os" and n in ("environ", "environb"): continue
        print(m, n, repr(v) if type(v) in (int, float, str, bytes, tuple) or isinstance(v, (int, tuple)) and m != "time" else type(v).__name__)
import errno, os, signal, socket
print(sorted(errno.errorcode.items())); print([os.strerror(i) for i in range(135)]); print([signal.strsignal(i) for i in range(1, 65)])
print(sorted(os.sysconf_names.items())); print(sorted(os.pathconf_names.items())); print(sorted(os.confstr_names.items()))
