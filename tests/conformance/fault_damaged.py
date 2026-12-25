# The reports of `faulthandler` when the memory of the interpreter is damaged: nothing in them may ask the allocator for memory.
import subprocess
import sys


def run(name, code):
    r = subprocess.run([sys.executable, "-c", code], capture_output=True, timeout=300)
    err = r.stderr.decode("utf-8", "replace").splitlines()
    print(name, r.returncode, err[:1], [x.split(" 0x")[0] for x in err if "most recent call first" in x],
          any(x.startswith('  File "<string>", line ') and x.endswith((" in spoil", " in use", " in <module>")) for x in err))


damage = """
import ctypes, faulthandler, sys, threading
keep = []
def spoil(first=16):
    # blocks that were freed between others that are not: the allocator keeps its lists in them
    for size in range(first, 400, 16):
        some = [ctypes.create_string_buffer(size) for _ in range(2000)]
        at = [ctypes.addressof(b) for b in some[::2]]
        keep.append(some[1::2])
        some.clear()
        for a in at: ctypes.memset(a - 32, 0x41, 48)
def use():
    for i in range(1000000): keep.append((bytes(i % 500), str(i) * (i % 40), [i]))
"""
run("all threads", damage + "faulthandler.enable()\nspoil()\nuse()")
run("one thread", damage + "faulthandler.enable(all_threads=False)\nspoil()\nuse()")
run("two threads", damage + "faulthandler.enable()\nthreading.Thread(target=threading.Event().wait, daemon=True).start()\nspoil()\nuse()")
# after a delay: between two statements, and in a call that does not end
run("in a loop", damage + "faulthandler.dump_traceback_later(1, exit=True)\nspoil(384)\nwhile True: pass")
run("in a call", damage + "sys.set_int_max_str_digits(0)\nfaulthandler.dump_traceback_later(1, exit=True)\nstr(1 << 60000000)")
