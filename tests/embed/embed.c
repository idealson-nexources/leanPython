/* Programs that embed the interpreter; tests/embed.sh compares what they print with embed.out, recorded with CPython 3.12.
   The first argument chooses the program. */
#include <Python.h>
#include <pthread.h>
#include <string.h>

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
#pragma GCC diagnostic ignored "-Wdeprecated-declarations"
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

int main(int argc, char **argv) {
    const char *name = argc > 1 ? argv[1] : "";
    if (!strcmp(name, "simple")) return simple();
    if (!strcmp(name, "config")) return config(argc - 1, argv + 1);
    if (!strcmp(name, "threads")) return threads();
    if (!strcmp(name, "lives")) return lives();
    if (!strcmp(name, "audited")) return audited();
    if (!strcmp(name, "places")) return places(argv[2]);
    return Py_BytesMain(argc, argv);
}
