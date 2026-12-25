#!/usr/bin/env python3
"""runtime.py NAME CHECKOUT [NOTE...]: runtime.json of a candidate, on the standard output. CHECKOUT: where it was built. Notes: known limits.
Paths are relative to CHECKOUT: the file may be shared."""
import hashlib, json, os, platform, subprocess, sys
name, top, *notes = sys.argv[1:]
def sh(*a, **k): return subprocess.run(a, cwd=top, capture_output=True, text=True, **k).stdout.strip()
def digest(p):
    with open(p, "rb") as f: return hashlib.file_digest(f, "sha256").hexdigest()
exe = os.path.join(top, ".lake/build/bin/leanPython")
libs = sh(*(["otool", "-L", exe] if sys.platform == "darwin" else ["ldd", exe])).splitlines()
system = " ".join(platform.mac_ver()[:1]) if sys.platform == "darwin" else platform.release()
print(json.dumps({
  "campaign": "C123", "corpus": "v1", "candidate": name,
  "sha": sh("git", "rev-parse", "HEAD"), "subject": sh("git", "log", "-1", "--format=%s"),
  "local_changes": sh("git", "status", "--short", "--untracked-files=no").splitlines(),
  "untracked": sh("git", "status", "--short", "--untracked-files=normal").count("??"),
  "platform": f"{sys.platform}-{platform.machine()}", "system": f"{platform.system()} {system}",
  "lean": open(os.path.join(top, "lean-toolchain")).read().strip(), "cpython_target": sh(exe, "-c", "import sys; print(sys.version.split()[0])"),
  "version_text": sh(exe, "-c", "import sys; print(sys.version)"), "soabi": sh(exe, "-c", "import sysconfig; print(sysconfig.get_config_var('SOABI'))"),
  "binary": {"path": ".lake/build/bin/leanPython", "sha256": digest(exe), "bytes": os.path.getsize(exe),
             "libraries": [l.strip() for l in libs[1 if sys.platform == "darwin" else 0:]],
             "standard_library": "in the program: CPython 3.12.16's, unmodified; `_json` and other modules of C are Lean code"},
  "build": ["install elan; the toolchain comes from lean-toolchain", f"git clone https://github.com/idealson-nexources/leanPython && cd leanPython && git checkout {sh('git', 'rev-parse', 'HEAD')}",
            "lake build", "macOS: Xcode's command line tools; Homebrew's openssl@3, sqlite. Linux: tests/build.sh installs what it needs"],
  "launch": "env -i PATH=/usr/bin:/bin HOME=$HOME LANG=C.UTF-8 TZ=UTC PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1 LEANPYTHON_CACHE= .lake/build/bin/leanPython -s PROGRAM",
  "never_set": ["LEANPYTHON_REPLACEMENTS", "LEANPYTHON_LIB"], "fallback_to_cpython": "none exists",
  "packages": "extension modules made for cpython-312 of the same system are loaded as they are", "limits": notes}, indent=1, ensure_ascii=False))
