# Constants that the system gives, whatever its version: numbers with two names, names that a module has or has not, capsules. The output is the same on
# Linux and on macOS, where most of the numbers differ.
import errno, fcntl, os, re, socket, sys, _socket
linux = sys.platform == "linux"

twice = {}
for n, v in vars(errno).items():
    if n[0] == "E": twice.setdefault(v, []).append(n)
print([errno.errorcode[getattr(errno, n)] for n in ("EWOULDBLOCK", "EAGAIN", "ENOTSUP", "ENOENT")])
print([names for v, names in twice.items() if errno.errorcode[v] != names[-1]], list(errno.errorcode) == list(twice), list(twice)[0] == errno.ENODEV)

names = """AF_QIPCRTR=42 IPPROTO_MPTCP=262 IPV6_DONTFRAG=62 IPV6_PATHMTU=61 IPV6_RECVPATHMTU=60 IP_BIND_ADDRESS_NO_PORT=24 SOL_RDS=276 TCP_CC_INFO=26 TCP_FASTOPEN=23
TCP_FASTOPEN_CONNECT=30 TCP_FASTOPEN_KEY=33 TCP_FASTOPEN_NO_COOKIE=34 TCP_INQ=36 TCP_KEEPIDLE=4 TCP_MD5SIG_EXT=32 TCP_NOTSENT_LOWAT=25 TCP_REPAIR_WINDOW=29
TCP_SAVED_SYN=28 TCP_SAVE_SYN=27 TCP_TX_DELAY=37 TCP_ULP=31 TCP_ZEROCOPY_RECEIVE=35"""
names = dict(n.split("=") for n in names.split())
for m in socket, _socket: print([n for n, v in names.items() if linux and getattr(m, n, None) != int(v)])

for m in socket, _socket: print(re.sub(" at 0x[0-9a-f]+", "", repr(m.CAPI)), type(m.CAPI))
import datetime, _datetime, unicodedata, ctypes
print(datetime.datetime_CAPI is _datetime.datetime_CAPI, type(datetime.datetime_CAPI), type(unicodedata._ucnhash_CAPI))
print(re.sub(" at 0x[0-9a-f]+", "", repr(ctypes.c_wchar_p("text")._objects)))
try: type(socket.CAPI)()
except TypeError as e: print(e)

print([n for n in vars(fcntl) if n.startswith("I_") and linux])
print(("SC_MINSIGSTKSZ" in os.sysconf_names) == linux, list(os.sysconf_names) == sorted(os.sysconf_names))
t = sys.thread_info
print(t.name, t.lock == ("semaphore" if linux else "mutex+cond"), t.version == (os.confstr("CS_GNU_LIBPTHREAD_VERSION") if linux else None))

import math, mmap, select, time
for m in errno, fcntl, math, mmap, select, time, socket._socket: print(m.__name__, repr(m.__doc__))
