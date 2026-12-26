# The headers and the Makefile that sysconfig names are there again after something has cleaned the caches of the user: files taken away, directories left.
import os, subprocess, sys, tempfile

code = """if 1:
    import os, sysconfig
    names = sysconfig.get_makefile_filename(), sysconfig.get_config_h_filename(), sysconfig.get_path("include") + "/Python.h"
    print([os.path.isfile(name) for name in names], [name for name in os.listdir(os.environ["XDG_CACHE_HOME"] + "/leanpython") if ".old" in name or name.endswith(str(os.getpid()))])
"""
with tempfile.TemporaryDirectory() as cache:
    os.mkdir(cache + "/leanpython")
    env = dict(os.environ, XDG_CACHE_HOME=cache, LEANPYTHON_CACHE="")
    def run(): print(subprocess.run([sys.executable, "-c", code], env=env, capture_output=True, text=True, check=True).stdout, end="")
    run()
    for place, _, names in os.walk(cache):
        for name in names: os.unlink(os.path.join(place, name))
    run()
    for place, _, names in os.walk(cache):
        for name in names:
            if name == "pyconfig.h": os.unlink(os.path.join(place, name))
    run()
    run()
