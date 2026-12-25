What the port to macOS touched, compared with CPython 3.12.16 on Linux (not on a Mac). Each program is run with both interpreters, and the outputs are compared.

| | `34b8a42` | `5c54401` |
|---|---|---|
| `maths.py`: `math`, `cmath`, bit for bit | `gamma`, `lgamma`: last bits | same |
| `fold.py`: `datetime`, `time` with a time zone | `fold=1` lost in `repr` | same |
| `variadic.py` with `varargs.c`: 30 functions of an extension, variable arguments and `va_list` | same | same |
| `constants.py`: `os` `socket` `select` `signal` `resource` `termios` `errno` `mmap` `fcntl` `time` `stat` `syslog` `sys` | see below | the same as before |

Constants that still differ: 21 are absent from `socket` (`Lib/Consts.lean` has them, but on Linux `Lib/Socket.lean` reads `constText`), and `_socket.CAPI`;
`errno.errorcode` gives `EWOULDBLOCK` and `EOPNOTSUPP` for 11 and 95, CPython `EAGAIN` and `ENOTSUP`; `SC_MINSIGSTKSZ` is absent from `os.sysconf_names`;
`fcntl` has 29 names `I_*` that this CPython has not; `sys.thread_info.version` is `NPTL`, not `NPTL 2.39`.
