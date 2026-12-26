import os, tempfile, warnings, gc
def fds(): return len(os.listdir("/dev/fd"))
d = tempfile.mkdtemp(); n0 = fds()
for i in range(700): open(f"{d}/file{i:04}", "w").close()
os.mkdir(d + "/sub")
it = os.scandir(d); print(fds() - n0); a = next(it); print(fds() - n0, a.is_dir() in (0, 1)); it.close(); print(fds() - n0, list(it)); it.close()
with os.scandir(d) as it: print(len(list(it)), fds() - n0, list(it))
with os.scandir(d + "/sub") as it: print(fds() - n0, next(it, "end"), fds() - n0)
with os.scandir(d) as it: next(it); print(fds() - n0)
print(fds() - n0)
def g():
    with os.scandir(d) as it: yield from it
i = g(); next(i); print(fds() - n0); i.close(); print(fds() - n0)
with warnings.catch_warnings(record=True) as w:
    warnings.simplefilter("always"); it = os.scandir(d); next(it); del it; gc.collect(); print([x.category.__name__ for x in w], str(w[0].message)[:27], fds() - n0)
    it = os.scandir(d); list(it); del it; it = os.scandir(d + "/sub"); del it; print(len(w), fds() - n0)
fd = os.open(d, os.O_RDONLY)
for _ in 1, 2: print(len(os.listdir(fd)), len(list(os.scandir(fd))), os.lseek(fd, 0, 1))
it = os.scandir(fd); e = next(it); print(e.path == e.name, e.stat().st_size >= 0); it.close(); print(len(os.listdir(fd))); os.close(fd)
for x in d + "/none", d + "/file0001", 999, d + "\0":
    for f in os.scandir, os.listdir:
        try: f(x)
        except (OSError, ValueError) as e: print(type(e).__name__, str(e).replace(d, "D"))
it = os.scandir(d); k = 0
for e in it:
    if e.is_file(): os.unlink(e); k += 1
print(k, os.listdir(d), sum(len(f) for _, _, f in os.walk(d)))
print(sorted(e.name for e in os.scandir(os.path.dirname(os.__file__)) if e.name.startswith("os"))[:1], "json" in [e.name for e in os.scandir(os.path.dirname(os.__file__)) if e.is_dir()])
os.rmdir(d + "/sub"); os.rmdir(d)
