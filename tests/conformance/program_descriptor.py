# A program given by the number of a descriptor: on macOS all that open `/dev/fd/N` share its position.
import os
import subprocess
import sys
import tempfile

text = "import sys\nprint('ran', sys.argv[1:], 12345678912345678912345)\n" + "# a long line\n" * 900 + "print('end')\n"
with tempfile.TemporaryDirectory() as d:
    with open(d + "/p.py", "w") as f:
        f.write(text)
    with open(d + "/p.py") as f:
        r = subprocess.run([sys.executable, f"/dev/fd/{f.fileno()}", "a"], pass_fds=[f.fileno()], capture_output=True, text=True)
        print(r.returncode, r.stdout, r.stderr)
r, w = os.pipe()
with subprocess.Popen([sys.executable, f"/dev/fd/{r}", "b"], pass_fds=[r], stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True) as p:
    os.close(r)
    try:
        with open(w, "w") as f:
            f.write(text)
    except BrokenPipeError:
        print("nobody reads")
    out, err = p.communicate()
print(p.returncode, out, err)
# a named pipe, and an archive
import threading
import zipfile

with tempfile.TemporaryDirectory() as d:
    os.mkfifo(d + "/pipe")
    t = threading.Thread(target=lambda: open(d + "/pipe", "w").write(text))
    t.start()
    r = subprocess.run([sys.executable, d + "/pipe", "c"], capture_output=True, text=True)
    t.join()
    print(r.returncode, r.stdout, r.stderr)
    with zipfile.ZipFile(d + "/a.zip", "w") as z:
        z.writestr("__main__.py", text)
    r = subprocess.run([sys.executable, d + "/a.zip", "d"], capture_output=True, text=True)
    print(r.returncode, r.stdout, r.stderr)
