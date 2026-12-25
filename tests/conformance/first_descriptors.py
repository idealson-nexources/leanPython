# A new process has no descriptor and no thread but those that it was given: the first file opened is number 3.
import subprocess, sys
code = """import os, sys
print(sorted(map(int, os.listdir('/proc/self/fd')))[:-1], len(os.listdir('/proc/self/task')))
f = open('/dev/null'); print(f.fileno(), os.pipe()); os._exit(0) if os.fork() == 0 else print(os.wait()[1], flush=True)
import threading
e = threading.Event(); t = threading.Thread(target=e.wait); t.start(); print(len(os.listdir('/proc/self/task'))); e.set(); t.join()"""
print(subprocess.run([sys.executable, "-W", "error", "-c", code], stdout=subprocess.PIPE, text=True).stdout)
