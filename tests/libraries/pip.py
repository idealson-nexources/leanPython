"""pip where the module `ssl` is absent: it works, and says why it cannot fetch anything."""
import os
import subprocess
import sys
import tempfile

env = {k: v for k, v in os.environ.items() if not k.lower().endswith("_proxy") and not k.startswith("PIP_")} | {"PIP_DISABLE_PIP_VERSION_CHECK": "1", "PIP_CONFIG_FILE": "/dev/null"}
with tempfile.TemporaryDirectory() as d:
    print(subprocess.run([sys.executable, "-m", "venv", d + "/v"], env=env).returncode)
    pip = [d + "/v/bin/python", "-m", "pip"]
    print(subprocess.run(pip + ["--version"], env=env, capture_output=True, text=True).stdout.split()[:2])
    os.makedirs(d + "/p")
    with open(d + "/p/pyproject.toml", "w") as f:
        f.write('[project]\nname = "p"\nversion = "1"\n')
    for args in (["install", "--retries", "0", "--index-url", "https://127.0.0.1:1/", "nothing"], ["list", "--format", "freeze"]):
        r = subprocess.run(pip + args, env=env, capture_output=True, text=True)
        print(r.returncode)
        print(r.stdout.replace(d, "D"), r.stderr.replace(d, "D"))
