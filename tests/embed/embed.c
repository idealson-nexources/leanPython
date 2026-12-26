/* Programs that embed the interpreter; tests/embed.sh compares what they print with embed.out, recorded with CPython 3.12.
   The first argument chooses the program. */
#include <Python.h>
#include <locale.h>
#include <pthread.h>
#include <string.h>

#pragma GCC diagnostic ignored "-Wdeprecated-declarations"

/* a module of the host, code, values, errors, the end */
static PyObject *twice(PyObject *self, PyObject *args) {
    long n;
    if (!PyArg_ParseTuple(args, "l", &n)) return NULL;
    return PyLong_FromLong(2 * n);
}
static PyMethodDef methods[] = {{"twice", twice, METH_VARARGS, "Twice the number."}, {0}};
static struct PyModuleDef definition = {PyModuleDef_HEAD_INIT, "host", 0, -1, methods};
static PyObject *init_host(void) { return PyModule_Create(&definition); }
static int simple(void) {
    printf("before: %d\n", Py_IsInitialized());
    PyImport_AppendInittab("host", init_host);
    Py_Initialize();
    printf("ready: %d\n", Py_IsInitialized());
    fflush(stdout);
    PyRun_SimpleString("import host, json, sys; print(json.dumps([host.twice(21), sys.version_info[:2], sys.argv])); x = 5");
    PyObject *x = PyObject_GetAttrString(PyImport_AddModule("__main__"), "x");
    printf("x = %ld\n", PyLong_AsLong(x));
    Py_DECREF(x);
    printf("status: %d\n", PyRun_SimpleString("1 / 0"));
    fflush(stdout);
    PyRun_SimpleString("import atexit; atexit.register(print, 'bye')");
    int end = Py_FinalizeEx();
    printf("end: %d, ready: %d\n", end, Py_IsInitialized());
    return 0;
}

/* settings and Py_RunMain; the arguments are those of python */
static int config(int argc, char **argv) {
    PyConfig config;
    PyConfig_InitPythonConfig(&config);
    PyStatus status = PyConfig_SetBytesArgv(&config, argc, argv);
    if (!PyStatus_Exception(status)) status = PyConfig_SetBytesString(&config, &config.program_name, "/nowhere/bin/host");
    if (!PyStatus_Exception(status)) status = PyConfig_Read(&config);
    if (!PyStatus_Exception(status)) status = PyWideStringList_Append(&config.warnoptions, L"error");
    if (!PyStatus_Exception(status)) {
        printf("verbose %d, optimize %d, argv %zd %ls, program %ls\n", config.verbose, config.optimization_level, config.argv.length,
               config.argv.items[0], config.program_name);
        fflush(stdout);
        status = Py_InitializeFromConfig(&config);
    }
    PyConfig_Clear(&config);
    if (PyStatus_IsExit(status)) { printf("exit %d\n", status.exitcode); return status.exitcode; }
    if (PyStatus_Exception(status)) Py_ExitStatusException(status);
    int code = Py_RunMain();
    printf("code %d, ready %d\n", code, Py_IsInitialized());
    return 0;
}

/* threads of the host, several lives */
static void *work(void *unused) {
    PyGILState_STATE state = PyGILState_Ensure();
    PyRun_SimpleString("found.append(threading.current_thread() is threading.main_thread())");
    PyGILState_Release(state);
    return unused;
}
static int threads(void) {
    for (int life = 0; life < 3; life++) {
        Py_InitializeEx(0);
        PyRun_SimpleString("import threading; found = []");
        PyThreadState *state = PyEval_SaveThread();
        pthread_t all[4];
        for (int i = 0; i < 4; i++) pthread_create(&all[i], 0, work, 0);
        for (int i = 0; i < 4; i++) pthread_join(all[i], 0);
        PyEval_RestoreThread(state);
        PyObject *math = PyImport_ImportModule("math"), *root = PyObject_CallMethod(math, "sqrt", "d", 16.0);
        printf("life %d: %g\n", life, PyFloat_AsDouble(root));
        fflush(stdout);
        Py_DECREF(root);
        Py_DECREF(math);
        PyRun_SimpleString("print(found)");
        if (Py_FinalizeEx() != 0) return 1;
    }
    return 0;
}

/* nothing of a life is left in the next one: codecs, built-in names, hooks, numbers of the interpreters */
static int made;
static int hook(const char *event, PyObject *args, void *data) {
    if (!strcmp(event, "cpython.PyInterpreterState_New")) made++;
    return 0;
}
static int lives(void) {
    for (int life = 0; life < 3; life++) {
        PySys_AddAuditHook(hook, 0);
        PyConfig config;
        PyConfig_InitPythonConfig(&config);
        PyConfig_SetBytesString(&config, &config.stdio_encoding, life == 1 ? "latin_1" : "utf-8");
        PyConfig_SetBytesString(&config, &config.stdio_errors, "strict");
        PyStatus status = Py_InitializeFromConfig(&config);
        PyConfig_Clear(&config);
        if (PyStatus_Exception(status)) Py_ExitStatusException(status);
        PyRun_SimpleString("import builtins, codecs, sys, warnings, csv\n"
            "print(sys.stdout.encoding, type(codecs.lookup('cp1252')).__name__, codecs.lookup('cp1252').name, 'encodings.cp1252' in sys.modules, hasattr(builtins, 'mine'),\n"
            "    'mine' in csv.list_dialects(), sys.getrecursionlimit(), warnings.filters[:1] == [1])\n"
            "builtins.mine = 1; csv.register_dialect('mine'); sys.setrecursionlimit(900); warnings.filters.insert(0, 1)\n"
            "codecs.register_error('mine', lambda e: ('', e.end)); codecs.register(lambda n: None)\n");
        PyThreadState *first = PyThreadState_Get();
        for (int i = 0; i < 2; i++) {
            PyThreadState *other = Py_NewInterpreter();
            printf("interpreter %lld, made %d\n", (long long)PyInterpreterState_GetID(PyInterpreterState_Get()), made);
            Py_EndInterpreter(other);
            PyThreadState_Swap(first);
        }
        fflush(stdout);
        if (Py_FinalizeEx() != 0) return 1;
    }
    return 0;
}

/* a hook in C gets the code that each interpreter runs, and nobody ends the interpreters: what one of them left is not met again by the next ones */
static long codes;
static int look(const char *event, PyObject *args, void *data) {
    if (!strcmp(event, "exec") && PyTuple_GET_SIZE(args) == 1 && PyCode_Check(PyTuple_GET_ITEM(args, 0))) codes++;
    return 0;
}
static int audited(void) {
    PySys_AddAuditHook(look, 0);
    Py_InitializeEx(1);
    for (int i = 0; i < 3; i++) {
        long before = codes;
        Py_NewInterpreter();
        PyRun_SimpleString("import textwrap, json; class_ = type('C', (), {}); print(json.dumps(textwrap.wrap('a b', 1)))");
        printf("%d\n", codes > before);
    }
    fflush(stdout);
    Py_Finalize();
    return 0;
}

/* the home, where the library and the modules in C are looked for; the next interpreter still has it, until another one is given */
static void place(const char *what, const wchar_t *text, const char *prefix) {
    char *s = Py_EncodeLocale(text ? text : L"(none)", NULL);
    size_t n = strlen(prefix);
    printf("  %s: %s%s\n", what, strncmp(s, prefix, n) ? "" : "PREFIX", strncmp(s, prefix, n) ? s : s + n);
    PyMem_Free(s);
}
static int places(const char *prefix) {
    char home[4096];
    snprintf(home, sizeof home, "%s:/nowhere", prefix);
    for (int i = 0; i < 4; i++) {
        if (i == 0 || i == 3) {
            wchar_t *w = Py_DecodeLocale(i ? prefix : home, NULL);
            Py_SetPythonHome(w);
            PyMem_RawFree(w);
        }
        if (i == 0 || i == 2) Py_SetProgramName(i ? L"/some/where/else" : L"/nowhere/bin/host");
        Py_InitializeEx(0);
        printf("start %d\n", i);
        place("home", Py_GetPythonHome(), prefix);
        place("prefix", Py_GetPrefix(), prefix);
        place("exec_prefix", Py_GetExecPrefix(), prefix);
        place("program", Py_GetProgramName(), prefix);
        place("full path", Py_GetProgramFullPath(), prefix);
        place("last entry", wcsrchr(Py_GetPath(), L':') + 1, prefix);
        fflush(stdout);
        PyRun_SimpleString("import sys, textwrap; print(' ', sys.exec_prefix == sys.base_exec_prefix, textwrap.dedent('  ok'))");
        Py_FinalizeEx();
    }
    return 0;
}

/* what a program asks for before the start, in its order: texts, memory, options, then a seed of the hashes, its own (1), that of an environment that it
   changes itself (2), none in spite of the environment (3), that of the environment ignored by an isolated start (4) */
static int from_hook;
static int count(const char *event, PyObject *args, void *data) { from_hook += *(int *)data; return 0; }
static void show_text(const char *bytes) {
    size_t n;
    wchar_t *w = Py_DecodeLocale(bytes, &n);
    printf("%zu:", n);
    for (size_t i = 0; i < n; i++) printf(" %lx", (long)w[i]);
    printf("\n");
    PyMem_RawFree(w);
}
static void *seeded(void *kind) {
    static int one = 1;
    int k = *(char *)kind - '0';
    setlocale(LC_CTYPE, "C.UTF-8");
    show_text("plain \303\251\344\200\200\360\237\230\200");
    show_text("\377 \303 \355\240\200 \360\217\277\277 \364\220\200\200 \300\200 \342\202");
    wchar_t *name = Py_DecodeLocale("python3", NULL);
    Py_SetProgramName(name);
    PyMem_RawFree(name);
    char *room = PyMem_RawCalloc(3, 100);
    room = PyMem_RawRealloc(room, 1000);
    printf("%d\n", room[299]);
    PyMem_RawFree(room);
    PySys_AddAuditHook(count, &one);
    PySys_AddWarnOption(L"ignore");
    PySys_ResetWarnOptions();
    PySys_AddWarnOption(L"error");
    PySys_AddXOption(L"mine=1");
    static struct _inittab table[] = {{"host", init_host}, {0}};
    PyImport_ExtendInittab(table);
    putenv("PYTHONHASHSEED=42");
    PyConfig config;
    if (k == 4) PyConfig_InitIsolatedConfig(&config); else PyConfig_InitPythonConfig(&config);
    if (k == 4) config.use_hash_seed = -1;
    PyConfig_SetString(&config, &config.run_command, L"pass");
    PyWideStringList list = {0, NULL};
    PyWideStringList_Append(&list, L"b");
    PyWideStringList_Insert(&list, 0, L"a");
    PyWideStringList_Insert(&list, 9, L"c");
    PyConfig_SetWideStringList(&config, &config.argv, list.length, list.items);
    PyStatus status = PyWideStringList_Insert(&list, 1, L"d");
    printf("%d %zd %ls %ls %ls %ls\n", PyStatus_Exception(status), list.length, list.items[0], list.items[1], list.items[2], list.items[3]);
    config.parse_argv = 0;
    if (k == 1) { config.use_hash_seed = 1; config.hash_seed = 123; }
    if (k == 3) config.use_hash_seed = 0;
    printf("ready: %d\n", Py_IsInitialized());
    fflush(stdout);
    status = Py_InitializeFromConfig(&config);
    PyConfig_Clear(&config);
    if (PyStatus_Exception(status)) Py_ExitStatusException(status);
    PyRun_SimpleString(k < 3 ? "fixed = True" : "fixed = False");
    PyRun_SimpleString("import sys, host\n"
        "h = hash('some text'), hash(b'bytes')\n"
        "print(sys.flags.hash_randomization, h if fixed else h != (-6049656278619578758, 7511367640258423090), host.twice(2), sys.argv, sys.warnoptions, sys._xoptions)\n"
        "print({'one': 1, 'two': 2}['t' + 'wo'], {'x', 'y'} >= {chr(120)}, getattr(sys, 'ver' + 'sion_info')[:2], len({'a%d' % i for i in range(1000)}), flush=True)");
    printf("%d\n", from_hook > 0);
    fflush(stdout);
    Py_FinalizeEx();
    return NULL;
}

/* the first seed stays for all the lives of a process */
static int again(void) {
    for (int life = 0; life < 4; life++) {
        PyConfig config;
        PyConfig_InitPythonConfig(&config);
        config.use_hash_seed = life != 2;
        config.hash_seed = life == 2 ? 0 : 7 + life;
        if (life == 3) { config.use_hash_seed = -1; putenv("PYTHONHASHSEED=99"); }
        PyStatus status = Py_InitializeFromConfig(&config);
        PyConfig_Clear(&config);
        if (PyStatus_Exception(status)) Py_ExitStatusException(status);
        PyRun_SimpleString("import sys; print(sys.flags.hash_randomization, hash('some text'), hash(b'bytes'), flush=True)");
        if (Py_FinalizeEx() != 0) return 1;
    }
    return 0;
}

/* the functions that may be called before the start, each in a process of its own: what they answer, and the seed of `PyConfig` is taken all the same */
static int before(int k) {
    PyMemAllocatorEx old, other;
    static Py_tss_t key = Py_tss_NEEDS_INIT;
    switch (k) {
    case 0: printf("%d\n", !strncmp(Py_GetVersion(), "3.12.", 5)); break;
    case 1: printf("%s %d\n", Py_GetPlatform(), strstr(Py_GetCopyright(), "Python Software Foundation") != 0); break;
    case 2: printf("%d %d\n", Py_GetCompiler()[0] == '[' || Py_GetCompiler()[1] == '[', *Py_GetBuildInfo() != 0); break;
    case 3:
        for (int d = 0; d < 3; d++) {
            PyMem_GetAllocator(d, &old);
            PyMem_SetAllocator(d, &old);
            PyMem_GetAllocator(d, &other);
            printf("%d\n", old.malloc == other.malloc && old.free == other.free);
            if (d) continue;  /* the two others need an interpreter */
            char *p = other.calloc(other.ctx, 2, 50);
            p = other.realloc(other.ctx, p, 5000);
            printf("%d\n", p[99]);
            other.free(other.ctx, p);
        }
        break;
    case 4:
        printf("%d", PyThread_tss_create(&key));
        PyThread_tss_set(&key, &key);
        printf(" %d\n", PyThread_tss_get(&key) == &key);
        PyThread_tss_delete(&key);
        break;
    case 5: PyEval_InitThreads(); printf("%d %d %d\n", PyEval_ThreadsInitialized(), PyGILState_Check(), PyGILState_GetThisThreadState() == 0); break;
    case 6: printf("%d %d\n", PyInterpreterState_Main() == 0, _PyThreadState_UncheckedGet() == 0); break;
    case 7: {
        PyObjectArenaAllocator old, now;
        PyObject_GetArenaAllocator(&old);
        PyObject_SetArenaAllocator(&old);
        PyObject_GetArenaAllocator(&now);
        char *p = now.alloc(now.ctx, 1 << 18);
        p[100] = 7;
        printf("%d %d\n", p[100], now.alloc == old.alloc && now.free == old.free);
        now.free(now.ctx, p, 1 << 18);
        break;
    }
    case 8: Py_IgnoreEnvironmentFlag = 1; printf("%d", Py_GETENV("PATH") == 0); Py_IgnoreEnvironmentFlag = 0; printf(" %d\n", Py_GETENV("PATH") != 0); break;
    }
    PyConfig config;
    PyConfig_InitPythonConfig(&config);
    config.use_hash_seed = 1;
    config.hash_seed = 5;
    fflush(stdout);
    PyStatus status = Py_InitializeFromConfig(&config);
    PyConfig_Clear(&config);
    if (PyStatus_Exception(status)) Py_ExitStatusException(status);
    PyRun_SimpleString("print(hash('some text'), flush=True)");
    return Py_FinalizeEx();
}
/* the name and the home are given back at once */
static int names(void) {
    printf("%d %d", Py_GetProgramName() == 0, Py_GetPythonHome() == 0);
    Py_SetProgramName(L"host");
    printf(" %ls %d %d\n", Py_GetProgramName(), Py_GetPath() == 0, Py_FinalizeEx());
    fflush(stdout);
    Py_Initialize();
    PyRun_SimpleString("print('run', flush=True)");
    return Py_FinalizeEx();
}

int main(int argc, char **argv) {
    const char *name = argc > 1 ? argv[1] : "";
    if (!strcmp(name, "simple")) return simple();
    if (!strcmp(name, "config")) return config(argc - 1, argv + 1);
    if (!strcmp(name, "threads")) return threads();
    if (!strcmp(name, "lives")) return lives();
    if (!strcmp(name, "audited")) return audited();
    if (!strcmp(name, "seeded")) {
        if (argc < 4) return seeded(argv[2]), 0;
        /* the interpreter starts in another thread than the one that loaded the library */
        pthread_t other;
        pthread_create(&other, 0, seeded, argv[2]);
        return pthread_join(other, 0);
    }
    if (!strcmp(name, "before")) return before(argv[2][0] - '0');
    if (!strcmp(name, "names")) return names();
    if (!strcmp(name, "again")) return again();
    if (!strcmp(name, "places")) return places(argv[2]);
    return Py_BytesMain(argc, argv);
}
