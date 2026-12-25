import ctypes, os
_l = ctypes.CDLL(None); _b = (ctypes.c_uint64 * 64)(); _p = os.getpid()
def use():
    "instructions, cycles, footprint, greatest footprint (rusage_info_v4)"
    if _l.proc_pid_rusage(_p, 4, _b): raise OSError
    # after the uuid (2 words): user, system, pkg wk, int wk, pageins, wired, resident, footprint ...
    return _b[31], _b[32], _b[9], _b[30]
