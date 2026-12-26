#!/usr/bin/env python3
"""What C may call before Lean has started, in a program that embeds the interpreter, touches no value of Lean (`unstarted`, VM/Capi/Core.lean).

    python3 tests/early.py [-v]      after `lake build libpython`

Reads the C that Lean made. Each function of EARLY is followed into those that it calls, down to C, but not where `unstarted` has said no and not after
`startLean`. A name of a value of Lean met on the way is an error: such values are null, or empty, until the modules are initialized."""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EARLY = """PyMem_RawMalloc PyMem_RawCalloc PyMem_RawRealloc PyMem_RawFree PyMem_Malloc PyMem_Free PyMem_GetAllocator PyMem_SetAllocator
PyObject_GetArenaAllocator PyObject_SetArenaAllocator Py_GETENV
PyLean_st_PyStatus_Ok PyLean_st_PyStatus_Error PyLean_st_PyStatus_NoMemory PyLean_st_PyStatus_Exit PyStatus_Exception PyStatus_IsError PyStatus_IsExit
PyLean_PyConfig_InitCompatConfig PyConfig_InitPythonConfig PyConfig_InitIsolatedConfig PyConfig_Clear PyLean_st_PyConfig_SetString PyLean_st_PyConfig_SetBytesString
PyLean_st_PyConfig_SetArgv PyLean_st_PyConfig_SetBytesArgv PyLean_st_PyConfig_SetWideStringList PyLean_st_PyWideStringList_Insert PyLean_st_PyWideStringList_Append
PyLean_PyPreConfig_InitCompatConfig PyPreConfig_InitPythonConfig PyPreConfig_InitIsolatedConfig
PyLean_st_Py_PreInitialize PyLean_st_Py_PreInitializeFromBytesArgs PyLean_st_Py_PreInitializeFromArgs PyLean_st_PyConfig_Read PyLean_st_Py_InitializeFromConfig
Py_DecodeLocale Py_SetProgramName PyLean_Py_SetProgramFullPath Py_SetPythonHome Py_SetPath Py_SetStandardStreamEncoding Py_IsInitialized PyLean_Py_IsCoreInitialized
PySys_ResetWarnOptions PySys_AddWarnOption PySys_AddXOption PySys_AddAuditHook PyImport_AppendInittab PyImport_ExtendInittab
PyThread_init_thread PyThread_allocate_lock PyThread_free_lock PyThread_acquire_lock PyThread_acquire_lock_timed PyThread_release_lock PyThread_get_thread_ident
PyThread_tss_alloc PyThread_tss_free PyThread_tss_create PyThread_tss_delete PyThread_tss_is_created PyThread_tss_get PyThread_tss_set
PyThread_create_key PyThread_set_key_value PyThread_get_key_value Py_GetVersion Py_GetPlatform Py_GetCopyright Py_GetCompiler Py_GetBuildInfo PyEval_InitThreads PyEval_ThreadsInitialized PyGILState_GetThisThreadState PyInterpreterState_Main PyInterpreterState_Head PyGILState_Check PyLean_PyThreadState_UncheckedGet PyMem_Calloc PyMem_Realloc
PyThread_get_thread_native_id PyOS_strtol PyOS_strtoul PyOS_mystricmp PyOS_mystrnicmp PyLean_wait""".split()

functions, values = {}, set()
IR = f"{ROOT}/.lake/build/ir"
paths = [p for p in [f"{IR}/LibPython.c"] if os.path.exists(p)] + [f"{d}/{n}" for d, _, ns in os.walk(f"{IR}/LeanPython") for n in ns if n.endswith(".c") and "/VM/Lib/" not in d]
for path in paths:
    text = open(path, encoding="utf-8", errors="replace").read()
    # up to the next declaration: a brace at the beginning of a line may only end a block
    for m in re.finditer(r"^(?:LEAN_EXPORT|static) [\w* ]*?\b(\w+)\([^;{]*\)\{\n(.*?)(?=^(?:LEAN_EXPORT|static|extern|#)|\Z)", text, re.M | re.S):
        functions.setdefault(m[1], m[2])
    # a value of a module: an object, or a number that is worked out when it starts; what is written as `const` is there from the beginning
    for m in re.finditer(r"^(?:LEAN_EXPORT |static |extern )(?!const)(?:lean_object\*|size_t|u?int\d+_t|double) (\w+)(?:;| = )", text, re.M):
        # those with a `_once` are made when they are first asked for, by functions that are followed too
        if f" {m[1]}_once = " not in text:
            values.add(m[1])


def faults(name):
    seen, todo, out = {name}, [(name, name)], []
    while todo:
        f, way = todo.pop()
        body = functions[f]
        # what follows `startLean` may use all; so may the branch where `unstarted` said no
        body = re.split(r"\blp_LeanPython_LeanPython_VM_Capi_startLean\(", body)[0]
        m = re.search(r"(v\w+) = lp_LeanPython_LeanPython_VM_Capi_unstarted\(\);\s*if \(\1 == 0\)\n\{", body)
        if m:
            depth, i = 1, m.end()
            while depth:
                depth += {"{": 1, "}": -1}.get(body[i], 0)
                i += 1
            body = body[:m.end()] + body[i:]
        for n in dict.fromkeys(re.findall(r"\b[A-Za-z_]\w*\b", body)):
            if n == "PyLean_load":  # the start itself
                continue
            if n in functions:
                # called, or only named for its address
                if n not in seen and re.search(rf"\b{n}\(", body):
                    seen.add(n)
                    todo.append((n, f"{way} > {n}"))
            elif n in values:
                out.append(f"{way}: {n}")
    return out, len(seen)


if __name__ == "__main__":
    bad = 0
    for f in EARLY:
        if f not in functions:
            print(f"{f}: not found")
            bad = 1
            continue
        out, n = faults(f)
        if "-v" in sys.argv:
            print(f"{f}: {n} functions")
        for line in out:
            print(line)
            bad = 1
    sys.exit(bad)
