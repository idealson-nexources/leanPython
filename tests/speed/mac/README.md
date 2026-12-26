# Speed and memory on macOS

`valgrind` does not run on macOS ARM64: these programs read the processor's own counters (`proc_pid_rusage`): instructions, cycles, memory of the process.
Run each with both interpreters, on a calm machine, with `PYTHONHASHSEED=0`; the first run of a new binary fills its cache and does not count.
`PYTHONDONTWRITEBYTECODE` must not be set: nothing would be written in the cache, and each run would compile the library again (up to 15 MB more).

- `run64.py ../programs.py OUT.tsv`: the 64 programs, best of five in one process; `cmp64.py A.tsv B.tsv` compares two results (B / A). Instructions repeat to 1 %, cycles of the short programs to 30 %.
- `micro.py [NAME ...]`: cycles and instructions of one elementary operation.
- `mem.py KIND`: memory of a small program at its end, and at most (MB).
