# The directories of the library that `sysconfig` gives, alone and in a virtual environment
import os
import subprocess
import sys
import tempfile
import venv

code = """
import os, sys, sysconfig
library = os.path.dirname(os.__file__)
print(sysconfig.get_path("stdlib") == library, sysconfig.get_path("platstdlib") == library, sysconfig.get_path("platstdlib") == f"{sys.prefix}/lib/python3.12")
print(os.path.isfile(sysconfig.get_path("stdlib") + "/os.py"), sorted(k for k, v in sysconfig.get_paths().items() if v.startswith(sys.prefix + "/")))
print(sysconfig.get_path("purelib") == f"{sys.prefix}/lib/python3.12/site-packages", sysconfig.get_path("purelib", "posix_user").startswith(library))
for scheme in sysconfig.get_scheme_names():
    print(scheme, sysconfig.get_path("stdlib", scheme) == library, sysconfig.get_paths(scheme, expand=False))
print(sysconfig.get_paths(vars={"base": "/b", "platbase": "/p"})["platstdlib"], sysconfig.get_paths(vars={"base": "/b"})["stdlib"] == library)
print(sorted(sysconfig.get_paths(vars={"base": "/b", "platbase": "/p", "installed_base": "/i", "installed_platbase": "/j"}).items()))
print(sysconfig.get_path("stdlib", vars={"platlibdir": "lib64"}) == sys.base_prefix + "/lib64/python3.12")
"""
with tempfile.TemporaryDirectory() as d:
    venv.create(d + "/v", symlinks=True)
    r = subprocess.run([d + "/v/bin/python", "-c", code], capture_output=True, text=True)
    print(r.stdout + r.stderr)
alone = "import os, sysconfig; print([sysconfig.get_path(n) == os.path.dirname(os.__file__) for n in ('stdlib', 'platstdlib')])"
print(subprocess.run([sys.executable, "-c", alone], capture_output=True, text=True).stdout)
