# The files that sysconfig names exist from the first call, in a virtual environment and in the process that has imported importlib too.
import subprocess, sys

code = """if 1:
    import os{0}, sysconfig
    make = sysconfig.get_makefile_filename()
    print(os.path.exists(make), os.path.basename(os.path.dirname(make)), os.path.basename(make))
    print(sysconfig.parse_config_h(open(sysconfig.get_config_h_filename())).get("SIZEOF_LONG"))
    print(make == sysconfig.get_makefile_filename(), sysconfig.get_makefile_filename.__name__, sysconfig.get_makefile_filename.__doc__)
    print(os.path.samefile(sysconfig.get_config_var("LIBPL"), os.path.dirname(make)))
    print("LDSHARED" in sysconfig._parse_makefile(make))
"""
for first in "", ", importlib.util":
    print(subprocess.run([sys.executable, "-c", code.format(first)], capture_output=True, text=True, check=True).stdout)
