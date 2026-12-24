# What turns `faulthandler` on at the start, and what `sys._xoptions` says of it.
import subprocess
import sys

code = "import sys, faulthandler; print(faulthandler.is_enabled(), sys._xoptions, sys.flags.dev_mode)"
for options, env in (
    ([], {}), (["-X", "dev"], {}), (["-X", "faulthandler"], {}), ([], {"PYTHONFAULTHANDLER": "1"}), ([], {"PYTHONDEVMODE": "1"}),
    (["-E"], {"PYTHONFAULTHANDLER": "1"}), (["-I", "-X", "dev"], {}),
):
    import os
    env_ = {k: v for k, v in os.environ.items() if k not in ("PYTHONFAULTHANDLER", "PYTHONDEVMODE")} | env
    r = subprocess.run([sys.executable, *options, "-c", code], capture_output=True, text=True, env=env_)
    print(options, env, r.stdout.strip(), r.stderr[-200:])
