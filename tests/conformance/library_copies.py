# Files of the library copied, archived, and asked for their extended attributes
import errno
import filecmp
import io
import os
import shutil
import sys
import tarfile
import tempfile
import zipfile

library = os.path.dirname(os.__file__)
file = library + "/json/tool.py"
text = open(file, "rb").read()


def names(top):
    return sorted(os.path.relpath(os.path.join(d, f), top) for d, _, fs in os.walk(top) for f in fs if "__pycache__" not in d)


def said(f, *a, **k):
    try:
        return f(*a, **k)
    except OSError as e:
        return errno.errorcode[e.errno], e.filename == a[0]


with tempfile.TemporaryDirectory() as d:
    for copy in shutil.copy, shutil.copy2, shutil.copyfile:
        new = copy(file, f"{d}/{copy.__name__}.py")
        print(copy.__name__, open(new, "rb").read() == text, filecmp.cmp(file, new, shallow=False), os.stat(new).st_mtime == os.stat(file).st_mtime)
    shutil.copystat(file, new)
    shutil.copymode(file, new)
    print(os.stat(new).st_mtime == os.stat(file).st_mtime, os.stat(new).st_mode == os.stat(file).st_mode)
    skip = shutil.ignore_patterns("__pycache__")
    print(names(shutil.copytree(library + "/json", d + "/json", ignore=skip)))
    print(names(shutil.copytree(library + "/importlib", d + "/importlib", ignore=skip, symlinks=True)) == names(library + "/importlib"))
    print(names(shutil.copytree(library + "/json", d + "/json", ignore=skip, dirs_exist_ok=True)))
    data = io.BytesIO()
    with tarfile.open(fileobj=data, mode="w:gz") as t:
        t.add(library + "/json", "json", filter=lambda i: None if "__pycache__" in i.name else i)
        t.add(file, "one.py")
    data.seek(0)
    with tarfile.open(fileobj=data) as t:
        print(sorted(m.name for m in t), t.extractfile("one.py").read() == text, t.getmember("json").isdir(), t.getmember("one.py").isreg())
        t.extractall(d + "/tar", filter="data")
    print(names(d + "/tar"), open(d + "/tar/json/tool.py", "rb").read() == text)
    with zipfile.ZipFile(d + "/z.zip", "w") as z:
        z.write(file, "tool.py")
        print(z.read("tool.py") == text)
    made = shutil.make_archive(d + "/made", "tar", library, "json")
    print("json/tool.py" in tarfile.open(made).getnames())
    print(open(shutil.move(new, d + "/moved"), "rb").read() == text)

if hasattr(os, "listxattr"):
    # nothing can be written to the files of the binary; those of CPython are left alone
    ours = hasattr(sys.implementation, "_leanpython")
    for path in file, os.fsencode(file), library, file + ".none":
        for k in {}, {"follow_symlinks": False}:
            print(said(os.listxattr, path, **k), said(os.getxattr, path, "user.none", **k), said(os.getxattr, path, b"user.none", **k), said(os.getxattr, path, "", **k))
            there = not str(path).rstrip("'").endswith(".none")
            for f, a in (os.setxattr, (b"v",)), (os.removexattr, ()):
                print(said(f, path, "user.x", *a, **k) == ("EROFS" if there else "ENOENT", True) if ours else True)
    fd = os.open(file, os.O_RDONLY)
    print(os.listxattr(fd), said(os.getxattr, fd, "user.none"), said(os.setxattr, fd, "user.x", b"v") == ("EROFS", True) if ours else True)
    try:
        os.listxattr(fd, follow_symlinks=False)
    except ValueError as e:
        print(e)
    os.close(fd)
