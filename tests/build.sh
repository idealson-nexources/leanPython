#!/bin/bash
# build.sh [DIRECTORY]: on a fresh Ubuntu machine, installs the version of Lean that this repository names (from GitHub; default ~/lean) and builds the interpreter.
# Prints the hash of the program: results are comparable only when it is the same. About half an hour with four processors.
cd "$(dirname "$0")/.." || exit 1; set -e; v=$(sed 's/.*://' lean-toolchain); d=${1:-$HOME/lean}; b=$d/lean-${v#v}-linux/bin
command -v zstd > /dev/null || { apt-get update -q; apt-get install -y -q --no-upgrade zstd; }  # a new container has no lists of packages
[ -x "$b/lake" ] || { mkdir -p "$d"; curl -fsSL "https://github.com/leanprover/lean4/releases/download/$v/lean-${v#v}-linux.tar.zst" | tar --zstd -x -C "$d"; }
PATH=$b:$PATH lake build leanPython; git log --oneline -1 | cat; sha256sum .lake/build/bin/leanPython
