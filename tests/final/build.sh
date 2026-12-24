#!/bin/bash
# build.sh [COMMIT]: from a fresh clone to the interpreter and its libpython, without elan (its host may be out of reach): Lean's toolchain comes from github.com.
#   LEAN_HOME   where the toolchain goes (default ~/lean); 3.3 GB. FINAL_WORK as for setup.sh. zstd is needed: `setup.sh packages`.
# With COMMIT, refuses to build another one. Result: .lake/build/bin/leanPython, .lake/build/lib/embed; the last lines give its hash. 35 minutes or more on 4 processors.
set -e
R=$(realpath "$(dirname "$(readlink -f "$0")")/../.."); L=${LEAN_HOME:-$HOME/lean}; cd "$R"
V=$(sed 's/.*:v//' lean-toolchain)
if [ -n "$1" ]; then [ "$(git rev-parse HEAD)" = "$(git rev-parse "$1^{commit}")" ] || { echo "HEAD is not $1"; exit 1; }; fi
[ -z "$(git status --porcelain)" ] || { echo "the clone is not clean"; exit 1; }
if [ ! -x "$L/lean-$V-linux/bin/lake" ]; then
  mkdir -p "$L"; rm -rf "$L/n"; mkdir "$L/n"
  curl -sSfL --retry 4 "https://github.com/leanprover/lean4/releases/download/v$V/lean-$V-linux.tar.zst" | zstd -dc | tar -x -C "$L/n"
  mv "$L/n/lean-$V-linux" "$L/"; rmdir "$L/n"
fi
export PATH=$L/lean-$V-linux/bin:$PATH; lean --version
lake build; python3 tools/libpython.py
sha256sum .lake/build/bin/leanPython; git log -1 --format='%h %s'; echo "export PATH=$L/lean-$V-linux/bin:\$PATH"
