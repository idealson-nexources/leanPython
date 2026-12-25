# every function of a module in C, called with 0..5 plain objects, and with a keyword
import sys, importlib, re as R
m = sys.argv[1]
SKIP = set("""abort fork forkpty pause wait setsid sync breakpoint input _exit setpgrp getlogin acquire_lock lock_held exit exit_thread interrupt_main _sigsegv _sigabrt _sigfpe _read_null _stack_overflow _fatal_error_c_thread register dump_traceback enable
 quit copyright credits license help daemon_threads_allowed allocate_lock allocate start_new_thread start_new breakpointhook _clear_type_cache _debugmallocstats displayhook excepthook settrace setprofile _settraceallthreads _setprofileallthreads run_exitfuncs _clear raise_signal sigwait set_wakeup_fd
 tzset cpu_count urandom initscr start_color update_panels thread_detach vhangup posix_fallocate shutdown freeze collect sleep call_tracing set_int_max_str_digits _baserepl unshare setns closerange""".split())
def show(e): return R.sub("0x[0-9a-f]+", "0x", f"{type(e).__name__}: {e}")[:150]
def call(f, *a, **k):
    try: r = f(*a, **k)
    except TypeError as e: return show(e)
    except BaseException as e: return "other " + type(e).__name__
    return "ok"
mod = importlib.import_module(m); o = object(); keep = sys.stdout; import io, os
out = os.fdopen(os.dup(1), "w")
for n, f in sorted(vars(mod).items()):
    if n in SKIP or type(f).__name__ != "builtin_function_or_method" or getattr(f, "__module__", None) not in (m, "builtins", "posix", None) : continue
    for k in range(7):
        sys.stdout = io.StringIO(); r = call(f, *[o] * k); sys.stdout = keep
        print(m, n, k, "->", r, file=out, flush=True)
    sys.stdout = io.StringIO(); r = call(f, zzz=1); r2 = call(f, o, zzz=1); r3 = call(f, o, o, zzz=1); sys.stdout = keep
    print(m, n, "kw0 ->", r, file=out); print(m, n, "kw1 ->", r2, file=out); print(m, n, "kw2 ->", r3, file=out, flush=True)
